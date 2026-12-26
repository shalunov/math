import OrdinaryCodes1634

/-! Ordinary two-valued semantics of the decoder assertions, independent
of any assumptions on cardinal arithmetic. In particular the universality
test quantifies over all Cantor-square functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open Cardinal EastonBV Borel FaceRead InvariantsUniversality.KunenBorel
open IU.Model1636

abbrev CantorSquare := Cantor × Cantor → Cantor

def ReceivesAll (D : CantorSquare) : Prop :=
  ∀ G : CantorSquare, ∃ f g : Cantor → Cantor, ∀ x y, D (f x,g y) = G (x,y)

def interpret (F : Borel.Decoder Prop) : CantorSquare :=
  fun z => cantor (F (bitsOf z.1) (bitsOf z.2))

def represent (D : CantorSquare) : Borel.Decoder Prop :=
  fun x y => bitsOf (D (cantor x,cantor y))

theorem every_decoder (D : CantorSquare) : interpret (represent D) = D := by
  funext z
  simp only [interpret,represent,cantor_bits]

theorem stream_eq (x y : Stream) : equal x y ↔ x = y := by
  simp only [equal,iInf_Prop_eq,same_iff]
  exact ⟨fun h => funext fun i => propext (h i),fun h _ => h ▸ Iff.rfl⟩

theorem lawful_any (F : Borel.Decoder Prop) (p : Prop) : lawful p F := by
  intro x y u v b _ hx hy hb
  exact (stream_eq _ _).mpr (congrArg₂ F ((stream_eq _ _).mp (hx hb))
    ((stream_eq _ _).mp (hy hb)))

theorem unary_any (f : Stream → Stream) : unary f :=
  fun x y h => (stream_eq _ _).mpr (congrArg f ((stream_eq x y).mp h))

theorem ordinary_square (F : Borel.Decoder Prop) :
    realUniversal F = ⊤ ↔ ReceivesAll (interpret F) := by
  constructor
  · intro h G
    obtain ⟨f,g,_,_,hw⟩ := (square_max h).2 (represent G) ⊤ (lawful_any _ _)
    refine ⟨fun x => cantor (f (bitsOf x)),fun y => cantor (g (bitsOf y)),fun x y => ?_⟩
    have he := (stream_eq _ _).mp (hw (bitsOf x) (bitsOf y) trivial)
    simp only [interpret,bits_cantor,he,represent,cantor_bits]
  · intro h
    refine square_truth ⟨lawful_any _ _,fun A _ _ => ?_⟩
    obtain ⟨f,g,hw⟩ := h (interpret A)
    refine ⟨fun x => bitsOf (f (cantor x)),fun y => bitsOf (g (cantor y)),
      unary_any _,unary_any _,fun x y _ => (stream_eq _ _).mpr ?_⟩
    simpa only [interpret,bits_cantor] using congrArg bitsOf (hw (cantor x) (cantor y))

theorem ordinary_bits {F : Borel.Decoder Prop} (h : namedBits F) (n : ℕ) :
    ClosedUnion {z : Cantor × Cantor | interpret F z n = true} := by
  obtain ⟨D,_,hf,he⟩ := h n
  have hset : {z : Cantor × Cantor | interpret F z n = true} = propTest D := by
    ext z
    have heq : propRows z = ![bitsOf z.1,bitsOf z.2] := by
      funext i
      fin_cases i <;> rfl
    change bitsOf (cantor (F (bitsOf z.1) (bitsOf z.2))) n ↔ IU1633.Names.test D (propRows z)
    rw [bits_cantor,heq,he]
  rw [hset]
  exact prop_test_fsigma D hf

set_option maxHeartbeats 700000 in
theorem ordinary_exclusion
    (h : ∀ (F : Borel.Decoder Prop) (n : ℕ),
      realUniversal F ⊓ bitTest (fun x y => F x y n) = ⊥)
    (D : CantorSquare) (hd : ReceivesAll D) (n : ℕ) :
    ¬ MeasurableSet {z : Cantor × Cantor | D z n = true} := by
  intro hm
  have hh : realUniversal (represent D) = ⊤ :=
    (ordinary_square _).mpr (by rw [every_decoder]; exact hd)
  have ht : bitTest (fun x y => represent D x y n) :=
    ordinary_borel (s := {z : Cantor × Cantor | D z n = true}) hm
  have hboth : realUniversal (represent D) ∧ bitTest (fun x y => represent D x y n) :=
    ⟨hh.ge trivial,ht⟩
  exact (h (represent D) n).le hboth

theorem ordinary_none
    (h : (⨆ F : Borel.Decoder Prop, realUniversal F) = ⊥)
    (D : CantorSquare) : ¬ ReceivesAll D := by
  intro hd
  have hh : realUniversal (represent D) = ⊤ :=
    (ordinary_square _).mpr (by rw [every_decoder]; exact hd)
  exact ((le_iSup realUniversal (represent D)).trans_eq h) (hh.ge trivial)

theorem ordinary_arithmetic (h : Display Prop) :
    Cardinal.continuum.{0} = ℵ_ 2 ∧ (2 : Cardinal.{0}) ^ (ℵ_ 1) = ℵ_ 3 :=
  ⟨two_power_aleph0.symm.trans (prop_power (final_matrix h.1)),prop_power (final_matrix h.2)⟩

theorem ordinary_positive {W : Name Prop} (h : Positive W) :
    Cardinal.continuum.{0} = ℵ_ 2 ∧ (2 : Cardinal.{0}) ^ (ℵ_ 1) = ℵ_ 3 ∧
    ReceivesAll (interpret (realizedDecoder W)) ∧
    ∀ n, ClosedUnion {z : Cantor × Cantor | interpret (realizedDecoder W) z n = true} :=
  ⟨(ordinary_arithmetic h.1).1,(ordinary_arithmetic h.1).2,
    (ordinary_square _).mp h.2.2.2.1,ordinary_bits h.2.1⟩

end IU1634.Finish
