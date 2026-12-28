import TreeTranspose
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

theorem direct (h : ChosenHull W H A U f p F g forms) (ops : Flips W A)
    (b : Triple W (V.ordered p q)) :
    Refines (tripleOrder W) (V.ordered (V.sUnion F) q) (V.ordered p q) ∧
      Direct W A (V.ordered (V.sUnion F) q) := by
  have m := h.master
  have l := Cross.lower_hand b m.refines
  refine ⟨⟨l,b,(Cross.step_simple _ _ _ _ _).mpr ⟨m.refines.2.2,
    ((Cross.step_simple _ _ _ _ _).mp ((tripleOrder W).refl _ l)).2⟩⟩,l,?_⟩
  intro D d e z j
  obtain ⟨N,n,i⟩ := ops D d
  obtain ⟨a,B,u,r,w,_,s⟩ := h.registered n
  obtain ⟨t,t₀,c⟩ := e.2 z j.1
  obtain ⟨y,v,J,k,k₀,k₁,rfl⟩ := split_triple W (e.1 _ t₀)
  have below := (Cross.step_simple _ _ _ _ _).mp (c.trans j).2.2
  have sub := down (m.extendsFilter _ r).2.2 below.1
  have pair := (stock_pair W _ _).mpr k₀
  obtain ⟨a',m₀,_,rfl⟩ := s.1.2.2.2 _ _ _ pair ⟨J,rfl⟩ (((pres V).valid _).mpr k)
    ((i _ _ pair k).mpr t₀) (fun no => no.blocks k sub (refl _))
  have o := h.ready.candidate.slice
  obtain ⟨_,v₀⟩ := StemCode.valid_stems_exist W
  have k' := o.d.hull.elements _ w (count_single v₀ s.1.1 s.1.2.1) _ m₀
  have r' := (o.entry.mp (m.filter.sub _ r)).1
  obtain ⟨_,t₁,t₂,t₃,t₄⟩ := h.ready.supports _ _ _ n (o.d.hull.pairs _ _ r' k') (s.1.2.2.1 _ m₀)
  have t₅ := (i _ _ (s.1.1 _ m₀) (((pres V).valid _).mp t₂)).mp t₃
  obtain ⟨_,l₁,l₂⟩ := flat (e.1 _ t₀) (e.1 _ t₅) (down t₄ sub)
  exact ⟨_,o.d.hull.pairs _ _ t₁ k',t₅,_,l₁.trans c,l₂⟩

theorem direct_master (W : Stock V) (name : EdgeName W N) (forms : List Formula)
    (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U f, Universe V k χ H ∧ Ready W H A U f N (missing :: forms) ∧
      V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∀ p, V.mem p A → Valid V p →
        ∃ F g R w, Stage W H A U f N p F g R w (missing :: forms) ∧
          ∀ q, Triple W (V.ordered p q) →
            Refines (tripleOrder W) (V.ordered (V.sUnion F) q) (V.ordered p q) ∧
            Direct W A (V.ordered (V.sUnion F) q) := by
  obtain ⟨X,x⟩ := V.cartesian W.Q W.Q
  obtain ⟨_,_,_,_,_,_,h,d,l,o,s,t⟩ :=
    prepare_over W (missing :: forms) (X :: N :: params) c (fun _ => Flips W)
      (fun h p q _ _ => flips W h p q)
  have r : Ready W _ _ _ _ N (missing :: forms) :=
    ⟨d,l,List.mem_cons_self ..,name,t N (by simp),_,t X (by simp),x⟩
  refine ⟨_,_,_,_,_,_,h,r,s,fun _ u => t _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u)),?_⟩
  intro p m v
  obtain ⟨_,_,_,_,a⟩ := r.run m v
  exact ⟨_,_,_,_,a,fun _ b => direct a.hull o b⟩

end IU13B2.Dyadic.InternalTree
