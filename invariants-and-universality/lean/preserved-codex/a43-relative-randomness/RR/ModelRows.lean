import RR.ModelPiece
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- The whole sequence of internally definable predicates is relatively
open on one closed piece. The piece is chosen before the row. -/
theorem open_rows (ad : AD M) {P : N M → Real M → Prop}
    (d : ChoiceDef M P) (k : N M) :
    ∃ U C : Real M, Thin (OpenAt U 0) k ∧
      ∀ a, ¬OpenAt U 0 a → ∀ i, P i a ↔ OpenAt C i a := by
  let X := M.power M.omega
  let B := fun z => ∃ a b : Real M, z = M.ordered a.v b.v ∧
    ∀ i, bit b i = 1 ↔ P i a
  have l : D (base M) B := by
    apply D.exR;apply D.exR
    let a := (RV.view (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    apply D.and ((V.root M).up.up.eq (a.v.ord b.v))
    apply D.allN
    let t := Num.norm (V.last (base M).up.up)
    exact ((bitD b.up t).eq (Num.const _)).iff (d t a.up)
  obtain ⟨R,e⟩ := sep (M.power (M.power X)) l
  have t : Total M R := by
    intro a
    obtain ⟨b,r⟩ := sep M.omega (d (Num.norm (V.root M)) (RV.const a))
    let v : Real M := ⟨b,fun z hz => ((r z).mp hz).1⟩
    refine ⟨v,(e _).mpr ⟨pair_bound ((M.power_spec _ _).mpr a.sub)
      ((M.power_spec _ _).mpr v.sub),a,v,rfl,fun i => ?_⟩⟩
    rw [bit_one]
    change M.mem i.v b ↔ _
    rw [r,asN_v,and_iff_right i.ok]
  obtain ⟨U,C,h,q⟩ := near_piece ad t k
  refine ⟨U,C,h,fun a s i => ?_⟩
  obtain ⟨b,g,w⟩ := q a s
  obtain ⟨a',b',j,v⟩ := ((e _).mp g).2
  obtain ⟨x,y⟩ := op_inj (M:=M) j
  rw [Real.ext x]
  exact (v i).symm.trans (by rw [← Real.ext y,← Real.ext x];exact w i)

end RR.Internal
