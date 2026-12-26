import IU323Decode
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def Few (M : Model.{u}) (P : M.obj → Prop) :=
  ∃ n : N M, ∃ s, ∀ x, P x → ∃ i : N M, i < n ∧ read M s i.v = x

variable {P Q R : M.obj → Prop}
theorem Few.mono (h : Few M P) (e : ∀ x, Q x → P x) : Few M Q := by
  obtain ⟨n,s,hs⟩ := h
  exact ⟨n,s,fun x hx => hs _ (e _ hx)⟩

theorem fewOf {F : M.obj → M.obj} (n : N M) (d : V (base M) F)
    (h : ∀ x, P x → ∃ i : N M, i < n ∧ F i.v = x) : Few M P := by
  obtain ⟨s,hs⟩ := graph M.omega d
  refine ⟨n,s,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := h _ hx
  exact ⟨i,hi,hs.rd i.ok⟩

theorem fewOne (x : M.obj) : Few M (fun y => y = x) :=
  fewOf 1 (V.const x) fun _ e => ⟨0,next 0,e.symm⟩

theorem Few.or (h : Few M P) (k : Few M Q) : Few M (fun x => P x ∨ Q x) := by
  obtain ⟨n,s,hs⟩ := h
  obtain ⟨m,t,ht⟩ := k
  apply fewOf (S (ev (plus n m))) (F:=fun z => if hi (div2 (asN M z)) = 0 then
    read M s (lo (div2 (asN M z))).v else read M t (lo (div2 (asN M z))).v)
    (by unfold div2 toggle; apply V.ite <;> fx)
  intro x hx
  rcases hx with h|h
  · obtain ⟨i,hi,rfl⟩ := hs _ h
    have e := evlt (tll hi (leP n m))
    exact ⟨ev i,trans (next _) (trans e (next _)),by simp only [asN_v,div_even,lo_cp,hi_cp,ite_true]⟩
  · obtain ⟨i,hi,rfl⟩ := ht _ h
    exact ⟨S (ev i),trans (evlt (tll hi (leQ n m))) (next _),
      by simp only [asN_v,div_odd,lo_cp,hi_cp,ite_eq_right nz]⟩

theorem Few.combine {F : M.obj → M.obj → M.obj}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {f g : Δ → M.obj}, V B f → V B g →
      V B (fun x => F (f x) (g x))) (h : Few M P) (k : Few M Q)
    (e : ∀ z, R z → ∃ x y, P x ∧ Q y ∧ F x y = z) : Few M R := by
  obtain ⟨n,s,hs⟩ := h
  obtain ⟨m,t,ht⟩ := k
  apply fewOf (cp n m) (F:=fun z => F (read M s (lo (asN M z)).v) (read M t (hi (asN M z)).v))
    (by apply d <;> fd)
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := e _ hz
  obtain ⟨i,hi,rfl⟩ := hs _ hx
  obtain ⟨j,hj,rfl⟩ := ht _ hy
  exact ⟨cp i j,cp_lt (tll (strictR _ hj) (monoL _ (le_of_lt hi))),by rw [asN_v,lo_cp,hi_cp]⟩

theorem Few.image {F : M.obj → M.obj}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {f : Δ → M.obj}, V B f → V B (fun x => F (f x)))
    (h : Few M P) (e : ∀ z, R z → ∃ x, P x ∧ F x = z) : Few M R := by
  obtain ⟨n,s,hs⟩ := h
  apply fewOf n (F:=fun z => F (read M s z)) (by apply d; fo)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := e _ hz
  obtain ⟨i,hi,rfl⟩ := hs _ hx
  exact ⟨i,hi,rfl⟩

theorem subsets (h : FiniteIn M a) : Few M (fun z => M.sub z a) := by
  obtain ⟨n,s,hs⟩ := h
  let P := fun (m : N M) (z : M.obj) => ∀ x, M.mem x z → ∃ i : N M, i < m ∧ read M s i.v = x
  have u : ∀ m : N M, Few M (P m) := by
    apply D.ind
    · unfold Few P; fo
    · apply (fewOne M.empty).mono
      intro x hx
      exact M.ext _ _ fun y => ⟨fun hy => by
        obtain ⟨i,hi,_⟩ := hx y hy
        exact (lt0 i hi).elim, fun hy => (M.empty_spec _ hy).elim⟩
    · intro m ih
      let r := read M s m.v
      let add := fun x => un M x (M.pair r r)
      have j : Few M (fun z => ∃ x, P m x ∧ add x = z) :=
        Few.image (F:=add) (by intro Δ B f k; exact (k.pair (V.const _)).su) ih (fun _ e => e)
      apply (ih.or j).mono
      intro z hz
      obtain ⟨x,hx⟩ := sep (M:=M) z (p:=fun y => y ≠ r) (by fo)
      have k : P m x := by
        intro y hy
        obtain ⟨h1,h2⟩ := (hx _).mp hy
        obtain ⟨i,hi,he⟩ := hz _ h1
        rcases ltS.mp hi with rfl|w
        · exact (h2 he.symm).elim
        · exact ⟨i,w,he⟩
      by_cases hr : M.mem r z
      · right; refine ⟨x,k,M.ext _ _ fun y => ?_⟩
        unfold add
        rw [memUn,hx,M.pair_spec]
        by_cases e : y = r <;> simp [e,hr]
      · left
        have e : z = x := M.ext _ _ fun y => by
          rw [hx]; exact ⟨fun hy => ⟨hy,fun e => hr (e ▸ hy)⟩,And.left⟩
        exact e.symm ▸ k
  exact (u n).mono fun _ hz x hx => hs x (hz _ hx)

end IU323
