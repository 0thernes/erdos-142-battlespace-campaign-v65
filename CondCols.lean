import CondCols.Gains

namespace CondCols

/-- Master theorem certifying all 83 labels (4,173 low knot tests + 167 high knot tests),
    all ray/slope/cover/sign invariants, and the strict threshold beat
    1 / (2 + 1.710815) = 200000 / 742163 > 10000 / 37109 (ZachL111). -/
theorem all_m01_gains_proved :
    checkThreshold = true
    ∧ checkHighAll = true
    ∧ checkLabelRange 0 21 = true
    ∧ checkLabelRange 21 42 = true
    ∧ checkLabelRange 42 63 = true
    ∧ checkLabelRange 63 83 = true :=
  ⟨threshold_and_signs_proved, high_label_proved,
   labels_0_20_proved, labels_21_41_proved, labels_42_62_proved, labels_63_82_proved⟩

end CondCols
