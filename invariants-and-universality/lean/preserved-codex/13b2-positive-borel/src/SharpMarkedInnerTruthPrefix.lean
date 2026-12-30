import SharpMarkedInnerTruthIterates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpBIff (a b : SharpBoundedFormula) : SharpBoundedFormula := (SharpBoundedFormula.imp a b).and (.imp b a)

theorem sharp_biff_sat (a b : SharpBoundedFormula) (s : Nat → V.obj) :
    (sharpBIff a b).sat V s ↔ (a.sat V s ↔ b.sat V s) := by
  unfold sharpBIff
  rw [SharpBoundedFormula.sat_and]
  exact ⟨fun ⟨h,j⟩ => ⟨h,j⟩,fun e => ⟨e.mp,e.mpr⟩⟩

def sharpBSucc (n i : Nat) : SharpBoundedFormula :=
  (SharpBoundedFormula.mem i n).and
    ((SharpBoundedFormula.allMem i (.mem 0 (n+1))).and
      (.allMem n ((SharpBoundedFormula.mem 0 (i+1)).or (.eq 0 (i+1)))))

theorem sharp_bsucc_sat (s : Nat → V.obj) (n i : Nat) :
    (sharpBSucc n i).sat V s ↔ s n = V.succ (s i) := by
  unfold sharpBSucc
  rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and]
  change (V.mem (s i) (s n) ∧ (∀ z, V.mem z (s i) → V.mem z (s n)) ∧
    ∀ z, V.mem z (s n) → ((SharpBoundedFormula.mem 0 (i+1)).or (.eq 0 (i+1))).sat V (push z s)) ↔ _
  constructor
  · rintro ⟨ht,sub,only⟩
    apply V.laws.ext
    intro z
    exact ⟨fun h => (V.mem_succ _ _).mpr ((SharpBoundedFormula.sat_or _ _ _).mp (only z h)),
      fun h => ((V.mem_succ _ _).mp h).elim (sub z) (fun e => e.symm ▸ ht)⟩
  · intro e
    refine ⟨e.symm ▸ (V.mem_succ _ _).mpr (.inr rfl),
      fun z h => e.symm ▸ (V.mem_succ _ _).mpr (.inl h),?_⟩
    intro z h
    exact (SharpBoundedFormula.sat_or _ _ _).mpr ((V.mem_succ _ _).mp (e ▸ h))

def sharpBRunPrefixRule : SharpBoundedFormula :=
  .allMem 1 (.allMem 2 (.imp (sharpBSucc 0 1)
    (.allMem 4 (.allMem 5
      (.imp (sharpBAtPair 4 3 1) (.imp (sharpBAtPair 4 2 0)
        (.allMem 7 (sharpBIff (.mem 0 1) (sharpBTruthStep 8 9 10 11 12 13 2 0)))))))))

def sharpBRunPrefix : SharpBoundedFormula :=
  (sharpBMap 0 1 2).and
    (((SharpBoundedFormula.imp (.mem 9 1) (sharpBAtPair 0 9 9))).and sharpBRunPrefixRule)

def sharpRunParams (V : ZFCModel.{0}) (W D A L R Q H : V.obj) : Nat → V.obj :=
  push W (push D (push A (push L (push R (push Q (push H (V.env V.empty)))))))

def sharpRunPrefix (V : ZFCModel.{0}) (F n W D A L R Q H : V.obj) : Prop :=
  V.Map F n W ∧ (V.mem V.empty n → V.atPair F V.empty V.empty) ∧
    ∀ i j P T, V.mem i n → V.mem j n → j = V.succ i →
      V.atPair F i P → V.atPair F j T → ∀ z, V.mem z D →
        (V.mem z T ↔ sharpTruthStep V A L R Q H P z)

theorem sharp_brun_prefix_sat {F n W D A L R Q H : V.obj}
    (bound : ∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) → V.mem j D) :
    sharpBRunPrefix.sat V (push F (push n (sharpRunParams V W D A L R Q H))) ↔
      sharpRunPrefix V F n W D A L R Q H := by
  let w := push F (push n (sharpRunParams V W D A L R Q H))
  change sharpBRunPrefix.sat V w ↔ _
  unfold sharpBRunPrefix sharpRunPrefix
  rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bmap_sat]
  refine and_congr_right fun fm => and_congr ?_ ?_
  · exact imp_congr Iff.rfl (sharp_bat_pair_sat _ _ _ _)
  · unfold sharpBRunPrefixRule
    change (∀ i, V.mem i n → ∀ j, V.mem j n →
      (sharpBSucc 0 1).sat V (push j (push i w)) → ∀ P, V.mem P W → ∀ T, V.mem T W →
      (sharpBAtPair 4 3 1).sat V (push T (push P (push j (push i w)))) →
      (sharpBAtPair 4 2 0).sat V (push T (push P (push j (push i w)))) →
      ∀ z, V.mem z D → (sharpBIff (.mem 0 1) (sharpBTruthStep 8 9 10 11 12 13 2 0)).sat V
        (push z (push T (push P (push j (push i w)))))) ↔ _
    have bits (i j P T z : V.obj) (zd : V.mem z D) :
        (sharpBIff (.mem 0 1) (sharpBTruthStep 8 9 10 11 12 13 2 0)).sat V
          (push z (push T (push P (push j (push i w))))) ↔
          (V.mem z T ↔ sharpTruthStep V A L R Q H P z) := by
      rw [sharp_biff_sat]
      exact iff_congr Iff.rfl (sharp_btruth_step_sat _ _ _ _ _ _ _ _ _
        (fun y h => bound z y zd (.inl h)) (fun y h => bound z y zd (.inr (.inl h)))
        (fun y h => bound z y zd (.inr (.inr h))))
    constructor
    · intro h i j P T ni nj e ip jt z zd
      exact (bits i j P T z zd).mp (h i ni j nj ((sharp_bsucc_sat _ _ _).mpr e)
        P (pair_domain fm ip).2 T (pair_domain fm jt).2
        ((sharp_bat_pair_sat (push T (push P (push j (push i w)))) 4 3 1).mpr ip)
        ((sharp_bat_pair_sat (push T (push P (push j (push i w)))) 4 2 0).mpr jt) z zd)
    · intro h i ni j nj e P _ T _ ip jt z zd
      exact (bits i j P T z zd).mpr (h i j P T ni nj ((sharp_bsucc_sat _ _ _).mp e)
        ((sharp_bat_pair_sat (push T (push P (push j (push i w)))) 4 3 1).mp ip)
        ((sharp_bat_pair_sat (push T (push P (push j (push i w)))) 4 2 0).mp jt) z zd)

end IU13B2.Dyadic.InternalTree.Loom
