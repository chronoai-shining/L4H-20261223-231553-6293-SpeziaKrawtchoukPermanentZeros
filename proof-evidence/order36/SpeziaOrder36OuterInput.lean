import ModularTree

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36
namespace SpeziaOrder36OuterInput
def outerFront : List (List Int) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
def outerSuffix : List (List Int) := [[2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2],
  [1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1],
  [3, 3, 3, 1, 1, 1, -1, -1, -1, -3, -3, -3],
  [-5, 0, 5, 2, 0, -2, -2, 0, 2, 5, 0, -5],
  [3, -3, 3, 1, -1, 1, -1, 1, -1, -3, 3, -3],
  [3, 3, 3, -1, -1, -1, -1, -1, -1, 3, 3, 3],
  [-5, 0, 5, -2, 0, 2, -2, 0, 2, -5, 0, 5],
  [3, -3, 3, -1, 1, -1, -1, 1, -1, 3, -3, 3],
  [1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1],
  [2, 0, -2, -2, 0, 2, 2, 0, -2, -2, 0, 2],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]
end SpeziaOrder36OuterInput
end SpeziaOrder36
