namespace Tower4c

/-- Exact rational number with positive denominator (reduced via Int.gcd). -/
structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr

namespace Q

def mkNorm (n : Int) (d : Nat) (h : d > 0) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : g > 1 then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) (Nat.lt_trans Nat.zero_lt_one hg)⟩
  else
    ⟨n, d, h⟩

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def mkPos (n : Int) (d : Nat) (h : d > 0 := by decide) : Q := mkNorm n d h

def add (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def sub (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : Q) : Q :=
  mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ofInt 0

def div (a b : Q) : Q := mul a (inv b)

def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def sq (a : Q) : Q := mul a a

def pow (a : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => mul a (pow a n)

def lt (a b : Q) : Bool :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def le (a b : Q) : Bool :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def gt (a b : Q) : Bool := lt b a
def ge (a b : Q) : Bool := le b a

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

/-- 24-term atanh Taylor enclosure for ln(x) on x > 1:
    y = (x-1)/(x+1) in (0, 1);
    lo = 2 * sum_{j=0}^{23} y^(2j+1) / (2j+1) < ln(x) < lo + 2 * y^49 / (49 * (1 - y^2)). -/
def logInterval24 (x : Q) : Q × Q :=
  let one := ofNat 1
  let two := ofNat 2
  let y := (x - one) / (x + one)
  let y2 := sq y
  let rec loop (j : Nat) (ypow : Q) (acc : Q) : Q :=
    match j with
    | 0 => acc
    | k + 1 =>
      let idx := 24 - (k + 1)
      let term := ypow / ofNat (2 * idx + 1)
      loop k (ypow * y2) (acc + term)
  let sum24 := loop 24 y (ofNat 0)
  let lo := two * sum24
  let y49 := pow y 49
  let tail := (two * y49) / (ofNat 49 * (one - y2))
  (lo, lo + tail)

end Q
end Tower4c
