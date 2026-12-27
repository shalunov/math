import IU882CategoryLaw
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


abbrev Joint (M : Model.{u}) := N M → Real M → Real M → Prop
structure Good (D₀ : Joint M) : Prop where
  formula : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x y : Γ → Real M},
    Num A i → RV A x → RV A y → D A (fun a => D₀ (i a) (x a) (y a))
  everywhere : ∀ n i x y, ∃ u v, agree i x u ∧ agree i y v ∧ D₀ n u v
  stable : ∀ n x y, D₀ n x y → ∃ i, ∀ u v, agree i x u → agree i y v → D₀ n u v

variable {P : Joint M}
theorem flipGood (h : Good P) : Good (fun n x y => P n y x) := by
  refine ⟨fun a b c => h.formula a c b,fun n i x y => ?_,fun n x y e => ?_⟩
  · obtain ⟨u,v,k,l,t⟩ := h.everywhere n i y x
    exact ⟨v,u,l,k,t⟩
  · obtain ⟨i,t⟩ := h.stable n y x e
    exact ⟨i,fun _ _ a b => t _ _ b a⟩

theorem sections (h : Good P) (E : Real M → Real M → Prop)
    (e : ∀ x y, (∀ n, P n x y) → E x y) :
    Comeager M (fun x => Comeager M (E x)) := by
  let T := fun i x => ∃ y, Cylinder (hi i) y ∧ P (lo i) x y
  apply cover (P:=T)
  · intro Γ A i r a b
    apply D.exR
    have y := RV.view (V.last A)
    exact (dCylinder a.hi.up y).and (h.formula a.lo.up b.up y)
  · intro i k x
    obtain ⟨u,v,l,m,t⟩ := h.everywhere (lo i) (plus k (lo (hi i))) x (basePoint (hi i))
    exact ⟨u,l.mono (leP _ _),v,cyl_ext (basis _) (m.mono (leQ _ _)),t⟩
  · rintro i x ⟨y,a,b⟩
    obtain ⟨n,k⟩ := h.stable _ _ _ b
    exact ⟨n,fun z r => ⟨y,a,k z y r (fun _ _ => rfl)⟩⟩
  · intro x a
    apply cover (P:=fun n y => P n x y) (fun i r => h.formula i (RV.const _) r) _ _ (e x)
    · intro n k y
      obtain ⟨z,b,c⟩ := a (cp n (cutWord y k))
      rw [hi_cp] at b
      rw [lo_cp] at c
      have d := cyl_agree (own y k) b
      rw [cutWord,lo_tab] at d
      exact ⟨z,d,c⟩
    · intro n y b
      obtain ⟨k,g⟩ := h.stable n x y b
      exact ⟨k,fun z r => g x z (fun _ _ => rfl) r⟩

theorem joinNear {i} {u v : Real M} (a : agree i x u) (b : agree i y v) :
    agree i (join x y) (join u v) := by
  intro j e
  rcases parity j with ⟨k,rfl|rfl⟩
  · exact (join_spec x y k).1.trans ((a k (llt (leP _ _) e)).trans (join_spec u v k).1.symm)
  · exact (join_spec x y k).2.trans ((b k (llt (leP _ _) (trans (next _) e))).trans
      (join_spec u v k).2.symm)

theorem joinGood {O : Real M} (d : Dense (hits O)) :
    Good (fun n x y => hits O n (join x y)) := by
  refine ⟨fun n u v => dHitsOpen _ n (u.join v),fun n i x y => ?_,fun n x y k => ?_⟩
  · obtain ⟨z,l,t⟩ := d n (ev i) (join x y)
    rw [← interleave_split z] at l t
    refine ⟨evenPart z,oddPart z,fun j e => ?_,fun j e => ?_,t⟩
    · exact (join_spec x y j).1.symm.trans ((l _ (trans (next _) (evlt e))).trans
        (join_spec _ _ j).1)
    · exact (join_spec x y j).2.symm.trans ((l _ (evlt e)).trans (join_spec _ _ j).2)
  · obtain ⟨i,u⟩ := openHits O n (join x y) k
    exact ⟨i,fun _ _ a b => u _ (joinNear a b)⟩

theorem parts (x y : Real M) : evenPart (join x y) = x ∧ oddPart (join x y) = y := by
  have k := interleave_split (join x y)
  constructor
  · apply Real.by_bit
    intro i
    exact (join_spec _ _ i).1.symm.trans
      ((congrArg (fun z => bit z (ev i)) k).trans (join_spec _ _ i).1)
  · apply Real.by_bit
    intro i
    exact (join_spec _ _ i).2.symm.trans
      ((congrArg (fun z => bit z (S (ev i))) k).trans (join_spec _ _ i).2)

theorem bothOrders {E : Real M → Real M → Prop}
    (d : Comeager M (fun z => E (evenPart z) (oddPart z))) :
    Comeager M (fun x => Comeager M (E x)) ∧
      Comeager M (fun y => Comeager M fun x => E x y) := by
  obtain ⟨O,k,l⟩ := d
  have e (x y : Real M) (t : ∀ n, hits O n (join x y)) : E x y := by
    have b := l _ t; dsimp only at b; rwa [(parts x y).1,(parts x y).2] at b
  have g := joinGood (O:=O) k
  exact ⟨sections g E e,sections (flipGood g) _ (fun y x => e x y)⟩
end IU882.Baire
