import IU11121RowsReindexFull
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem lens_agree (sp : Space V J Z) (l : Lens V J Z J Z h p) (l' : Lens V J Z J Z f q)
    (ctrl : Controls V Z A U) (sub : V.sub U J) (eq : ∀ i, V.mem i U → V.app h i = V.app f i)
    (mw : V.mem w Z) : V.mem (V.app p w) A ↔ V.mem (V.app q w) A := by
  have u := (l.mp.2 _ mw).1
  have v := (l'.mp.2 _ mw).1
  refine ctrl _ _ u v ?_
  intro i y mi
  have m := sub _ mi
  have left := (sp _).mp u
  have right := (sp _).mp v
  have read : V.app (V.app p w) i = V.app (V.app q w) i := by
    rw [l.view _ mw _ m,l'.view _ mw _ m,eq _ mi]
  exact ⟨fun e => (read.symm.trans (map_at left e)) ▸ (right.2 _ m).2,
         fun e => (read.trans (map_at right e)) ▸ (left.2 _ m).2⟩

/-- The separation requirement is imposed only on the two finite fields used to
approximate A and B. The actual view may move all the remaining coordinates. -/
theorem moving_lens (law : Data V J Z b c g μ)
    (pa : IU11121.Positive V.toSets b μ A) (pb : IU11121.Positive V.toSets b μ B) :
    ∃ U T, FiniteSubset V.toSets U J ∧ FiniteSubset V.toSets T J ∧
    ∀ h p f q, Lens V J Z J Z h p → Lens V J Z J Z f q → Away V f J U →
      (∀ i, V.mem i T → V.app h i = V.app f i) →
      ∃ S, IU11121.Positive V.toSets b μ S ∧ V.sub S A ∧
        ∀ w, V.mem w S → V.mem (V.app p w) B := by
  obtain ⟨a₁,a₂,ha,ka,qa⟩ := law.above_zero pa
  obtain ⟨b₁,b₂,hb,kb,qb⟩ := law.above_zero pb
  have hm := times_pos (times_pos ka kb) (next_pos (loss V))
  obtain ⟨D,d₀,md,ld,dd,ed⟩ := law.approx_field pa.1 qa hm
  obtain ⟨E,e₀,me,le,de,ee⟩ := law.approx_field pb.1 qb hm
  obtain ⟨_,U,fu,cu⟩ := (law.led.1 _).mp md
  obtain ⟨_,T,ft,ct⟩ := (law.led.1 _).mp me
  refine ⟨U,T,fu,ft,?_⟩
  intro h p f q lp lq away eq
  obtain ⟨R,mr,pre,_,_⟩ := lp.law_readout law law pb.1
  obtain ⟨S,it⟩ := intersection V.laws A R
  have ms := law.cap pa.1 mr it
  refine ⟨S,⟨ms,?_⟩,fun _ m => ((it _).mp m).1,
    fun _ m => ((pre _).mp ((it _).mp m).2).2⟩
  intro nil
  obtain ⟨F,mf,pf,ev,_⟩ := lp.law_readout law law (law.diff (law.field me) pb.1 de)
  obtain ⟨G,pg⟩ := project_event lq.mp E
  obtain ⟨I,ii⟩ := intersection V.laws D G
  have mix : Mix V D Z q E I := fun w => (ii _).trans (and_congr_right fun _ => pg w)
  obtain ⟨mi,_,_,_,_,r₁,r₂,w₁,w₂,w₃⟩ := lq.field_mass law law md me fu cu away mix
  have low := tensor_high ha ka hb kb r₁ r₂ w₁ w₂ w₃ ld le (loss V)
  have high := law.tiny_mix (law.diff (law.field md) pa.1 dd) mf (law.field mi) ms nil ed
    (by unfold cost; rw [ev];exact ee) (by
      intro w mw
      obtain ⟨dw,wz,ew⟩ := (mix _).mp mw
      by_cases ma : V.mem w A
      · by_cases mb : V.mem (V.app p w) B
        · exact .inr ((it _).mpr ⟨ma,(pre _).mpr ⟨wz,mb⟩⟩)
        exact .inl (.inr ((pf _).mpr ⟨wz,(de _).mpr
          ⟨(lens_agree law.alg.1 lp lq ct ft.1 eq wz).mpr ew,mb⟩⟩))
      exact .inl (.inl ((dd _).mpr ⟨dw,ma⟩))) hm
  exact (plus_incr _ ProductSpace.N.one_pos).not_ge (low.trans high)

end
end IU11121.Spectra.FreshRows
