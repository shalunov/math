module
public import WeightedClosurePlaces15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

def weightedSample (U:Rows n n) (w:Fin n→ℕ) (t:ℂ) (x:Vec n) : Vec n :=
  fun i=>t^(w i)*addMap U x i

def weightedLocus (V:Set (Point n)) (U:Rows n n) (w:Fin n→ℕ) (t:ℂ) (z:Vec n) : Prop :=
  ∀ f, Poly f → (∀s:ℂ,s≠0→∀p∈V,f (deform s (weightedSample U w s p.1))=0) → f (deform t z)=0

theorem clear_scaled (w:Fin n→ℕ) {f:Vec n→ℂ} (poly:Poly f) :
    ∃(k:ℕ) (g:(Option (Fin n)→ℂ)→ℂ), Poly g ∧
      ∀t:ℂ,t≠0→∀z:Vec n,g (deform t z)=t^k*f (fun i=>z i/t^(w i)) := by
  induction poly with
  | c c => exact ⟨0,_,Poly.c c,fun _ _ _=>by simp⟩
  | x i =>
    exact ⟨w i,_,Poly.x (some i),fun t ht z=>by change z i=t^_*(_/_);field_simp⟩
  | add _ _ ih ij =>
    obtain ⟨a,g,hg,eg⟩:=ih; obtain ⟨b,h,hh,eh⟩:=ij
    refine ⟨a+b,_,(((Poly.x none).pow b).mul hg).add (((Poly.x none).pow a).mul hh),?_⟩
    intro t ht z
    dsimp only
    rw [eg t ht z,eh t ht z];change t^b*_+t^a*_=_
    rw [pow_add];ring
  | mul _ _ ih ij =>
    obtain ⟨a,g,hg,eg⟩:=ih; obtain ⟨b,h,hh,eh⟩:=ij
    refine ⟨a+b,_,hg.mul hh,?_⟩
    intro t ht z
    dsimp only; rw [eg t ht z,eh t ht z,pow_add]; ring

theorem weighted_closed_nonzero (V:Set (Point n)) (U H:Rows n n) (hu:U*H=1) (hh:H*U=1)
    (w:Fin n→ℕ) (t:ℂ) (ht:t≠0) (z:Vec n) : weightedLocus V U w t z ↔
      addMap H (fun i=>z i/t^(w i)) ∈ addClosure V := by
  have polyL (A:Rows n n) (i:Fin n) : Poly (fun x=>addMap A x i) :=
    Poly.finsum Finset.univ _ (fun j=>(Poly.c ((A i j):ℂ)).mul (Poly.x j))
  constructor
  · intro close f poly hf
    obtain ⟨k,g,hg,e⟩:=clear_scaled w (poly.comp (addMap H) (polyL H))
    have cut : g (deform t z)=0 := by
      apply close g hg
      intro s hs p hp
      rw [e s hs]
      have can : (fun i=>weightedSample U w s p.1 i/s^(w i))=addMap U p.1 := by
        funext i; dsimp [weightedSample];field_simp
      rw [can,← add_comp,hh,EAC.add_one,hf p hp,mul_zero]
    rw [e t ht] at cut
    exact (mul_eq_zero.mp cut).resolve_left (pow_ne_zero _ ht)
  · intro actual f hf vanish
    let a:=fun y:Vec n=>deform t (weightedSample U w t y)
    have hpoly (j:Option (Fin n)) : Poly (fun y=>a y j) := by
      cases j with
      | none => exact Poly.c t
      | some i => exact (Poly.c (t^(w i))).mul (polyL U i)
    have h:=actual _ (hf.comp a hpoly) (fun p hp=>vanish t ht p hp)
    have undo : a (addMap H (fun i=>z i/t^(w i)))=deform t z := by
      apply congrArg (deform t); funext j
      change t^(w j)*addMap U (addMap H _) j=z j
      rw [← add_comp,hu,EAC.add_one];field_simp
    simpa only [undo] using h

theorem contact_onBase_of_closed {V:Set (Point n)} (h:WeightedContact V)
    (lift:∀u∈h.O,∀ᶠ (t:ℝ) in 𝓝[>] (0:ℝ), weightedLocus V h.U
      (fun i=>if i∈h.slow then h.a else h.b) (t:ℂ) (h.s (t,u))) : h.onBase := by
  intro u hu
  filter_upwards [lift u hu,self_mem_nhdsWithin] with t ht pos
  exact (weighted_closed_nonzero V h.U h.H h.right h.left _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt pos)) _).mp ht

end EAC.ResultI.Weighted15
end
