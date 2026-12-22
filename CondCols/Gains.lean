import CondCols.Data

namespace CondCols

def ipos (x : Int) : Int := if x > 0 then x else 0
def imin (a b : Int) : Int := if a < b then a else b
def thresh : Int := scale * uMargin

/-- Strict threshold beat over ZachL111 (10000/37109) and prior 125/464:
    1 / (2 + A) = 200000 / 742163 > 10000 / 37109 > 125 / 464. -/
def checkThreshold : Bool :=
  (A_num == 342163 && A_den == 200000)
  && (lim_num * (2 * A_den + A_num) == lim_den * A_den)
  && (lim_num * lewis_den > lewis_num * lim_den)
  && (lewis_num * 464 > 125 * lewis_den)
  && (uXi < uBmin && uBmin < uKnot && uKnot < uP && uP < uBw && uBw < uE)
  && (sOmitted > 0 && sTail > 0 && sF > 0 && sCoverF > 0)
  && (starts.length == 82 && labels.length == 83)

theorem threshold_and_signs_proved : checkThreshold = true := by decide +kernel

def highInt (d : Int) : Int :=
  let core := usBase + sY * d + sSkip * ipos (d - uXi)
              + sHead * imin uFlag d + sMid * ipos (d - uFlag)
  starts.foldl (fun acc p => acc - p.2 * imin uH (ipos (d - p.1))) core

def highKnots : List Int :=
  [0, uFlag, uXi] ++ starts.map (·.1) ++ starts.map (fun p => p.1 + uH)

def checkHighAll : Bool :=
  highKnots.all (fun d => highInt d > thresh)

theorem high_label_proved : checkHighAll = true := by decide +kernel

def cappedInt (B : Int) : Int :=
  let a1 := uClip + (sigNum * (B - uBmin)) / sigDen
  let a2 := ipos ((2 * B) / 3 - uA)
  imin a1 a2

def lowInt (ln : Line) (earlier : List (Int × Int)) (B g d : Int) : Int :=
  let v0 := ln.linear * B - ln.cost - ln.slope * g
            + ln.cover * ipos (3 * uA + 3 * g - 2 * B)
            - ln.pivot * ipos (B - uP)
            + sBonus * ipos (uKnot - B)
            - sWLoss * ipos (B - uBw)
            + sTailMass * (uHt - ipos (uP + g - B))
            - 2 * scale * ut + ln.coeff * d
  earlier.foldl (fun acc p => acc - p.2 * imin ln.h (ipos (d - p.1))) v0

def baseBs : List Int := [uBmin, uKnot, uP, uBw, uE]

def checkOneLabel (idx : Nat) (ln : Line) : Bool :=
  let earlier := starts.take idx
  let okSlope := ln.slope > 0 && (3 * ln.cover - ln.slope - sTailMass > 0)
  let okRay := (ln.linear - ln.pivot - sWLoss) * sigDen - ln.slope * sigNum > 0
               && (ln.linear - ln.pivot - sWLoss + ln.coeff) * sigDen - ln.slope * sigNum > 0
  let ends := earlier.map (fun p => p.1 + ln.h)
  let okEnds := ends.all (fun z => uE < z)
  let okBase := baseBs.all (fun B =>
    let g := cappedInt B
    let ok0 := lowInt ln earlier B g 0 > thresh
    if idx == 0 then ok0 else ok0 && (lowInt ln earlier B g B > thresh))
  let okTail := ends.all (fun B => lowInt ln earlier B (cappedInt B) B > thresh)
  okSlope && okRay && okEnds && okBase && okTail

def checkLabelRange (lo hi : Nat) : Bool :=
  let slice := (labels.drop lo).take (hi - lo)
  let rec go (i : Nat) : List Line → Bool
    | [] => true
    | ln :: rest => checkOneLabel i ln && go (i + 1) rest
  go lo slice

theorem labels_0_20_proved  : checkLabelRange 0  21 = true := by decide +kernel
theorem labels_21_41_proved : checkLabelRange 21 42 = true := by decide +kernel
theorem labels_42_62_proved : checkLabelRange 42 63 = true := by decide +kernel
theorem labels_63_82_proved : checkLabelRange 63 83 = true := by decide +kernel

end CondCols
