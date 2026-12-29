import RR.ModelStatement
import YuRelation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}

theorem cone_of_cofinal (ad : AD M) (P : Real M → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → D A (fun a => P (x a)))
    (inv : ∀ r s : Real M, degree r = degree s → P r → P s)
    (cof : ∀ b : Real M, ∃ r, TLe b r ∧ P r) : OnCone P := by
  have pd : PayDef M (fun p q => P (join (tape p) (tape q))) :=
    fun u v => d ((FnV.rd u).tape.join (FnV.rd v).tape)
  rcases determine (P:=fun p q => P (join (tape p) (tape q))) ad pd with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · refine ⟨code s, fun r hr => ?_⟩
    have u := bitIn r
    have h := w _ _ (runI_in hs u) u (playsI hs u)
    rw [tape_id] at h
    refine inv _ _ ?_ h
    exact (degree_eq _ _).mpr ⟨join_le (tape_le (computeRunI (codeRead hs hr)
      (Computes.self u))) (TLe.refl _),join_r _ _⟩
  obtain ⟨r,hr,p⟩ := cof (code s)
  have u := bitIn r
  have h := w _ _ u (runII_in hs u) (playsII hs u)
  rw [tape_id] at h
  exact False.elim (h (inv _ _ ((degree_eq _ _).mpr ⟨join_l _ _,
    join_le (TLe.refl _) (tape_le (computeRunII (codeRead hs hr) (Computes.self u)))⟩) p))

theorem random_def {F : Real M → M.obj} (f : Field F) (a : RV A x) :
    D A (fun z => RandomBelow F (x z)) := by
  unfold RandomBelow
  apply D.exR
  apply D.exR
  let u := (RV.view (V.last A)).up
  let v := RV.view (V.last A.up)
  exact ((f.graph a.up.up).eq (V.degree u)).and ((D.TLe v u).and (mlD a.up.up v))

theorem random_cone (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (cof : ∀ b : Real M, ∃ r, TLe b r ∧ RandomBelow F r) : OnCone (RandomBelow F) := by
  refine cone_of_cofinal ad _ (fun h => random_def f.1 h) ?_ cof
  rintro r s e ⟨y,v,q,l,m⟩
  refine ⟨y,v,(f.2.2 r s e).symm.trans q,l,fun g W c => m g W ?_⟩
  exact Computes.trans ((degree_eq _ _).mp e).2 c

theorem domain_upper {r s : Real M} {e : N M}
    (q : ∀ i : N M, bit s i = 1 ↔ Halts r (cp e i)) : TLe s (jump r) := by
  apply read_tape
  apply (Check.eq ((Computes.self (bitIn (jump r))).ap
    ((Computes.kon e).pair Computes.ident)) (Computes.kon 1)).congr
  intro i
  exact (jump_spec _ _).trans (q i).symm

end RR.Internal
