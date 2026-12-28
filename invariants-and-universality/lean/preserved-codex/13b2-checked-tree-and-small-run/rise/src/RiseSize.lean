import RiseRegular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax

theorem carrier_nat (W : Stock V) (M : Presentation (tripleOrder W)) (t : V.isTrans T)
    (i : V.mem M.carrier T) : V.mem V.omega T := by
  obtain ⟨p,v,_⟩ := weakest V
  have x := (triple_iff W p V.empty V.empty).mpr ⟨v,empty_stock W,
    fun _ u => (V.laws.empty_spec _ u).elim⟩
  have m := (components t (t _ i _ ((M.valid _).mpr x))).1
  have l : V.mem V.omega (C V) := (V.laws.power_spec _ _).mpr (refl _)
  have e : Eventual V V.omega V.omega := ⟨_,V.laws.infinity.1.1,
    fun _ j _ => ⟨fun _ => V.laws.infinity.1.1,fun _ => j⟩⟩
  exact (components t (t _ m _ (v.2.2.2 _ l e))).1

theorem inheritance (M : Presentation O) (h : Generic O G) (t : V.isTrans T) :
    ∃ R, (extension M h).isTrans R ∧
      (∀ x, V.mem x T → (extension M h).mem (h.name x) R) ∧
      (extension M h).AtMost R (check M h T) := by
  let K := extension M h
  obtain ⟨R,r⟩ := IU11121.Extension.image M h T
  change ∀ w, K.mem w R ↔ ∃ x, V.mem x T ∧ h.name x = w at r
  refine ⟨R,?_,fun _ m => (r _).mpr ⟨_,m,rfl⟩,?_⟩
  · intro x b y l
    obtain ⟨z,m,rfl⟩ := (r _).mp b
    obtain ⟨u,_,_,v,rfl⟩ := (h.members _ _).mp l
    exact (r _).mpr ⟨_,(components t (t _ m _ v)).1,rfl⟩
  obtain ⟨w,Y,f,d⟩ := evaluation_map M h T
  change K.Map w (check M h T) Y at f
  obtain ⟨g,e⟩ := K.relate R (check M h T) (K.env w)
    (fun s => K.atPair (s 2) (s 1) (s 0)) (by int16410)
  change K.Rel R (check M h T) g (fun x y => K.atPair w y x) at e
  refine disjoint_codes e ?_ (fun _ _ _ _ _ _ x y => (map_at f x).symm.trans (map_at f y))
  intro z i
  obtain ⟨x,b,rfl⟩ := (r _).mp i
  have u : K.mem (check M h x) (check M h T) := (old_iff M h _ _).mpr b
  exact ⟨check M h x,u,by rw [← d x b]; exact (f.2 _ u).2⟩

theorem large_pool (M : Presentation O) (h : Generic O G) (ord : V.Ordinal a) (st : RankStage V a B)
    (m : V.mem y B) (w : Stock (extension M h)) (Z : Presentation (tripleOrder w))
    (eq : h.name y = Z.carrier) : ∃ k χ, Universe V k χ B := by
  let K := extension M h
  let e := checkInclusion M h
  obtain ⟨k,c,v,_⟩ := ZFCModel.initial ord
  have inf : V.InfiniteCard k := by
    refine ⟨c,?_⟩
    rcases ord_compare V.omega_ord c.1 with b|l
    · rcases ord_compare c.1 V.omega_ord with u|i
      · exact .inl (V.laws.ext _ _ (fun x => ⟨b x,u x⟩))
      obtain ⟨T,t,p,j⟩ := stage_iff.mp ((st _).mp m)
      obtain ⟨R,r,d,z⟩ := inheritance M h t
      have l := carrier_nat w Z r (eq ▸ d _ p)
      obtain ⟨g,f,s⟩ := ZFCModel.trans j (small_of_equinum v)
      have n : K.AtMost (e.j T) (e.j k) := ⟨_,lift_map e f,lift_inj e f s⟩
      have u : K.mem (e.j k) K.omega := e.natural ▸ (e.mem _ _).mpr i
      exact (smaller K.omega_card u (ZFCModel.trans (sub_bound (r _ l)) (ZFCModel.trans z n))).elim
    exact .inr l
  obtain ⟨χ,j⟩ := boundary inf
  refine ⟨k,χ,inf,j,regular inf j,?_⟩
  intro x
  rw [st,stage_iff]
  exact ⟨fun ⟨_,t,i,l⟩ => ⟨_,t,i,ZFCModel.trans l (small_of_equinum v)⟩,
    fun ⟨_,t,i,l⟩ => ⟨_,t,i,ZFCModel.trans l (sym_bound v)⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
