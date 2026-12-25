from math import comb, prod
from pathlib import Path
import sys

def matrix(n, p):
    def choose(a,b):
        return comb(a,b) if 0 <= b <= a else 0
    return [[(sum((-1)**k*choose(j,k)*choose(n-1-j,i-k)
                  for k in range(min(i,j)+1)) + p//2) % p - p//2
             for j in range(n)] for i in range(n)]

def output(name, imports, code):
    conf = 'set_option maxHeartbeats 5000000\nset_option maxRecDepth 8192'
    Path(f'{name}.lean').write_text(
        '\n'.join(f'import {module}' for module in imports)
        +'\n\n'+conf+'\n\n'+code+'\n')

def list_str(rows):
    return '['+',\n  '.join(map(str,rows))+']'

def block_structure(n,p,q):
    name=f'SpeziaOrder{n}'
    a=matrix(n,p)
    r=n%q
    lo=[i for i in range(n) if i%q<r]
    hi=[i for i in range(n) if i%q>=r]
    l,h=len(lo),len(hi)
    assert all(a[i][j]==0 for i in hi for j in lo)
    reverse = [None]*n
    for pos,i in enumerate(lo): reverse[i] = f'Sum.inl {pos}'
    for pos,i in enumerate(hi): reverse[i] = f'Sum.inr {pos}'
    outer=[[a[i][j] for j in lo] for i in lo]
    inner=[[a[i][j] for j in hi] for i in hi]
    text=f'''namespace {name}

def reorderMap : Fin {l} ⊕ Fin {h} → Fin {n}
  | .inl i => ({lo} : List (Fin {n}))[i.val]?.getD 0
  | .inr i => ({hi} : List (Fin {n}))[i.val]?.getD 0

def inverseReorder (i : Fin {n}) : Fin {l} ⊕ Fin {h} :=
  ([{', '.join(reverse)}] : List (Fin {l} ⊕ Fin {h}))[i.val]?.getD (.inl 0)

def reorder : Fin {l} ⊕ Fin {h} ≃ Fin {n} where
  toFun := reorderMap
  invFun := inverseReorder
  left_inv := by
    show ∀ i : Fin {l} ⊕ Fin {h}, inverseReorder (reorderMap i) = i
    decide +kernel
  right_inv := by
    show ∀ i : Fin {n}, reorderMap (inverseReorder i) = i
    decide +kernel

def rho : ℤ →+* ZMod {p} := Int.castRingHom (ZMod {p})

def reduced : Matrix (Fin {n}) (Fin {n}) (ZMod {p}) := (speziaMatrix {n}).map rho

def fromRows {{n : ℕ}} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((rows[i.val]?).getD [])[j.val]?.getD 0

def outerRows : List (List ℤ) := {list_str(outer)}
def innerRows : List (List ℤ) := {list_str(inner)}
def outside : Matrix (Fin {l}) (Fin {l}) ℤ := fromRows outerRows
def inside : Matrix (Fin {h}) (Fin {h}) ℤ := fromRows innerRows

theorem lower_left_zero :
    ∀ i : Fin {h}, ∀ j : Fin {l}, reduced (reorder (.inr i)) (reorder (.inl j)) = 0 := by
  decide +kernel

theorem check_outer :
    ∀ i j : Fin {l}, rho (outside i j) = reduced (reorder (.inl i)) (reorder (.inl j)) := by
  decide +kernel

theorem check_inner :
    ∀ i j : Fin {h}, rho (inside i j) = reduced (reorder (.inr i)) (reorder (.inr j)) := by
  decide +kernel

def topRight : Matrix (Fin {l}) (Fin {h}) (ZMod {p}) :=
  fun i j => reduced (reorder (.inl i)) (reorder (.inr j))

theorem block_form : reduced.submatrix reorder reorder =
    Matrix.fromBlocks (outside.map rho) topRight 0 (inside.map rho) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact (check_outer i j).symm
  · rfl
  · exact lower_left_zero i j
  · exact (check_inner i j).symm

theorem permanent_mod_factor :
    rho (speziaMatrix {n}).permanent = rho outside.permanent * rho inside.permanent := by
  rw [← Matrix.permanent_map_ring]
  change reduced.permanent = _
  rw [← Matrix.permanent_reindex_equiv reorder reduced, block_form,
    Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_map_ring, Matrix.permanent_map_ring]

end {name}
'''
    output(name+'Blocks', ['Target','TriangularPermanent','Mathlib.Data.ZMod.Basic'], text)
    return outer,inner

def subtract(xs,ys):
    return [a-b for a,b in zip(xs,ys)]

def subtrees(totals, rows):
    pairs=[(1,totals)]
    for row in reversed(rows):
        pairs += [(-sign,subtract(sums,row)) for sign,sums in pairs]
    return pairs

def permanent_tree(totals,rows):
    if not rows:
        return prod(totals)
    h,*tail=rows
    return permanent_tree(totals,tail)-permanent_tree(subtract(totals,h),tail)

def block_certificate(n, p, label, rows):
    q=f'SpeziaOrder{n}'
    prefix=f'{q}{label}'
    outside = label=='Outer'
    size=len(rows)
    split = min(max(size-11,0), 12)
    front,suffix=rows[:split],rows[split:]
    totals=list(map(sum,zip(*rows)))
    all_parts=subtrees(totals,front)
    # Treat 16 leaf evaluations as one Lean module. Each theorem is exact over integers.
    leaf_names=[]
    leaves=[]
    signed=[]
    for index in range(0,len(all_parts),16):
        mod=f'{prefix}Leaves{index//16:03d}'
        leaves.append(mod)
        lines=[f'namespace {q}',f'open {prefix}Input','']
        for k,(sign,start) in enumerate(all_parts[index:index+16],index):
            val=permanent_tree(start,suffix) % p
            name=f'{label.lower()}Leaf{k}'
            leaf_names.append(name)
            signed.append(sign*val)
            lines.extend([f'theorem {name} : SpeziaCore.treeMod {p} {start} {label.lower()}Suffix = {val} := by',
                          '  decide +kernel',''])
        lines.append(f'end {q}')
        output(mod,[prefix+'Input'],'\n'.join(lines))
    part_defs=f'''namespace {q}
namespace {prefix}Input
def {label.lower()}Front : List (List Int) := {list_str(front)}
def {label.lower()}Suffix : List (List Int) := {list_str(suffix)}
end {prefix}Input
end {q}
'''
    output(prefix+'Input',['ModularTree'],part_defs)
    full=sum(signed)
    groups=[]
    # Rewrite terms in short sublists, keeping interpreter memory bounded.
    root=f'{label.lower()}Terms'
    suffix_id=label.lower()+'Suffix'
    vectors=[f'(({sign} : Int), {start})' for sign,start in all_parts]
    group_size=32
    for index in range(0,len(vectors),group_size):
        part=f'{root}{index//group_size:03d}'
        groups.append(part)
        refs=leaves[index//16:(index+group_size)//16]
        subset=all_parts[index:index+group_size]
        subresult=sum(signed[index:index+group_size])
        decl=f'''namespace {q}
open {prefix}Input

def {part} : List (Int × List Int) := [{', '.join(vectors[index:index+group_size])}]

theorem {part}_sum :
    ({part}.map (fun z => z.1 * SpeziaCore.treeMod {p} z.2 {suffix_id})).sum = {subresult} := by
  change (List.sum [
    {', '.join(f'({sign} : Int) * SpeziaCore.treeMod {p} {start} {suffix_id}' for sign,start in subset)}
  ]) = {subresult}
  simp only [{', '.join(leaf_names[index:index+group_size])}]
  decide +kernel

end {q}
'''
        output(f'{prefix}Sum{index//group_size:03d}',refs,decl)
    rows_id='outerRows' if outside else 'innerRows'
    target='outside' if outside else 'inside'
    equation=' ++ '.join(groups)
    sums=', '.join(g+'_sum' for g in groups)
    evaluate = f"  rw [{groups[0]}_sum]; decide +kernel" if len(groups)==1 else (
        f"  simp only [List.map_append, List.sum_append, {sums}]; decide +kernel"
    )
    code=f'''namespace {q}
open {prefix}Input

theorem {label.lower()}_exact : {target}.permanent % {p} = {full % p} := by
  have rows : ((List.finRange {size}).map fun i => List.ofFn ({target} i)) =
      {label.lower()}Front ++ {suffix_id} := by decide +kernel
  have totals : ({label.lower()}Front ++ {suffix_id}).foldl
      (List.zipWith (· + ·)) (List.replicate {size} (0 : Int)) = {totals} := by decide +kernel
  have prefixes : SpeziaCore.prefixTotals {totals} {label.lower()}Front =
      {equation} := by decide +kernel
  rw [← ryserEval_correct]
  simp only [ryserEval]
  rw [rows, totals, ← SpeziaCore.tree_eq_ryser, SpeziaCore.tree_split, SpeziaCore.terms_mod, prefixes]
{evaluate}

end {q}
'''
    output(prefix+'Exact',[q+'Blocks','CoreBridge']+[f'{prefix}Sum{i:03d}' for i in range(len(groups))],code)
    return full % p

output('CoreBridge',['CorePermanent','RyserEval'],'''theorem SpeziaCore.tree_eq_ryser (totals : List Int) (rows : List (List Int)) :
    SpeziaCore.tree totals rows = ryserTree totals rows := by
  induction rows generalizing totals with
  | nil => rfl
  | cons h t ih => simp only [SpeziaCore.tree, ryserTree, ih]''')
for n,p,q,expected in [tuple(map(int, sys.argv[1:5]))]:
    name=f'SpeziaOrder{n}'
    outer,inner=block_structure(n,p,q)
    x=block_certificate(n,p,'Outer',outer)
    y=block_certificate(n,p,'Inner',inner)
    assert x*y%p == expected
    print(n,x,y,expected,flush=True)
    output(name+'Nonzero',[name+'OuterExact',name+'InnerExact'],f'''namespace {name}

theorem residue : rho (speziaMatrix {n}).permanent = {expected} := by
  have hOuter := SpeziaCore.cast_mod_eq {p} _ _ outer_exact
  have hInner := SpeziaCore.cast_mod_eq {p} _ _ inner_exact
  rw [permanent_mod_factor]
  change (↑outside.permanent : ZMod {p}) * ↑inside.permanent = {expected}
  rw [hOuter,hInner]
  decide +kernel

theorem nonzero : (speziaMatrix {n}).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod {p}) ≠ {expected}) impossible

end {name}
''')
