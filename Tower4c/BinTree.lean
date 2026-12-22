namespace Tower4c

/-- Complete balanced binary tree of values (elaboration & recursion depth = log2 N). -/
inductive BinTree (α : Type) where
  | leaf (v : α)
  | node (l r : BinTree α)

namespace BinTree

def size {α : Type} : BinTree α → Nat
  | leaf _ => 1
  | node l r => size l + size r

def all {α : Type} (p : α → Bool) : BinTree α → Bool
  | leaf v => p v
  | node l r => all p l && all p r

end BinTree

/-- Balanced segment tree storing exact subtree sums so prefix-sum lookup has
    O(log N) = 14 kernel reduction depth (no O(N) thunk chain). Every internal
    node sum is kernel-verified against `l.total + r.total` via `checkSums`. -/
inductive SumTree where
  | leaf (v : Int)
  | node (tot : Int) (l r : SumTree)

namespace SumTree

def total : SumTree → Int
  | leaf v => v
  | node tot _ _ => tot

def size : SumTree → Nat
  | leaf _ => 1
  | node _ l r => size l + size r

/-- Kernel-verifies that every internal node stores the exact sum of its children. -/
def checkSums : SumTree → Bool
  | leaf _ => true
  | node tot l r => (tot == l.total + r.total) && checkSums l && checkSums r

def allLeaves (p : Int → Bool) : SumTree → Bool
  | leaf v => p v
  | node _ l r => allLeaves p l && allLeaves p r

/-- Kernel-verifies pointwise `min` relationship between three SumTrees. -/
def isPointwiseMin : SumTree → SumTree → SumTree → Bool
  | leaf a, leaf b, leaf c => c == min a b
  | node _ la ra, node _ lb rb, node _ lc rc =>
    isPointwiseMin la lb lc && isPointwiseMin ra rb rc
  | _, _, _ => false

/-- Exact (prefixSum_before_idx, value_at_idx) in at most `d` additions (depth <= 14). -/
def prefAndVal : Nat → SumTree → Nat → Int → Int × Int
  | _, leaf v, _, acc => (acc, v)
  | 0, node _ l _, _, acc => prefAndVal 0 l 0 acc
  | d + 1, node _ l r, idx, acc =>
    let half := 1 <<< d
    if idx < half then prefAndVal d l idx acc
    else prefAndVal d r (idx - half) (acc + l.total)

end SumTree
end Tower4c
