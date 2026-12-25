import CorePermanent
import Mathlib.Data.ZMod.Basic

namespace SpeziaCore

def prodMod (p : ℤ) : List Int → Int
  | [] => 1 % p
  | x :: xs =>
    let r := x % p
    if r = 0 then 0 else (r * prodMod p xs) % p

theorem prodMod_spec (p : ℤ) (xs : List Int) : prodMod p xs = xs.prod % p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodMod, List.prod_cons, ih]
    rw [Int.mul_emod x xs.prod p]
    split <;> rename_i h
    · simp only [h, zero_mul, Int.zero_emod]
    · rfl

def treeMod (p : ℤ) (totals : List Int) : List (List Int) → Int
  | [] => prodMod p totals
  | row :: rows => (treeMod p totals rows - treeMod p (List.zipWith (· - ·) totals row) rows) % p

theorem treeMod_spec (p : ℤ) (totals : List Int) (rows : List (List Int)) :
    treeMod p totals rows = tree totals rows % p := by
  induction rows generalizing totals with
  | nil => exact prodMod_spec _ _
  | cons row rows ih =>
    simp only [treeMod, tree, ih]
    exact (Int.sub_emod _ _ _).symm

theorem terms_mod (p : ℤ) (ls : List (Int × List Int)) (suffix : List (List Int)) :
    ((ls.map fun x => x.1 * tree x.2 suffix).sum) % p =
    ((ls.map fun x => x.1 * treeMod p x.2 suffix).sum) % p := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod (x.1*tree x.2 suffix), Int.add_emod (x.1*treeMod p x.2 suffix), ih,
      treeMod_spec]
    have h : (x.1*tree x.2 suffix)%p = (x.1*(tree x.2 suffix%p))%p := by
      rw [Int.mul_emod x.1 (tree x.2 suffix), Int.mul_emod x.1 (tree x.2 suffix%p)]
      simp only [Int.emod_emod]
    rw [h]

theorem cast_mod_eq (p : ℕ) (value expected : ℤ) (h : value % (p : ℤ) = expected) :
    (value : ZMod p) = (expected : ZMod p) := by
  rw [← h, ZMod.intCast_mod]

end SpeziaCore
