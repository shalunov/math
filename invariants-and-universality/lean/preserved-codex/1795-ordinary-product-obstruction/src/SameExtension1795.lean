import OrdinaryAxes1795

/-! Ordinary set-generic consequences at the exact scope of the
ordinary §17.9.4 donor, with the same universe, power, reals and axes.
Only the primitive incidence graphs of a host list are supplied. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

abbrev ResultCode (M : Hull.{u}) (V : S.{u}) (κ : Cardinal.{u}) (Rl : S.{u}) :=
  Coding V (segment M ℵ₀) (segment M κ) Rl

def MissAll (V : S.{u}) (κ θ : Cardinal.{u}) (M : Hull.{u}) (C : ResultCode M V κ Rl) :=
  ∀ H : Hosts V, ∀ J ∈ segment M (2 ^ κ), ∃ f, H.testGraph C J f ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
      (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
      (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v ∧
      ∀ p : Fin n ≃ I, ∃ W table, H.Miss C (orderKeys M p) v J W table

theorem missAll (c : Frame V m) (C : ResultCode M V κ Rl)
    (q : segment M (2 ^ κ) ∈ V) (axes : AllAxes M V κ θ Rl) : MissAll V κ θ M C := by
  intro H J hj
  obtain ⟨f,hf⟩ := H.makeTests C c (c.down q hj)
  refine ⟨_,hf,fun n hn => ?_⟩
  obtain ⟨I,hi,ht,X,v,e,g,a,r,d⟩ := axes n hn
  exact ⟨I,hi,ht,X,v,e,g,a,r,d,fun p => H.omitBank C c (orderIn p d c) d r q hj⟩

structure Receiver (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) : Prop where
  frame : ∃ (D : Type u) (_ : CompleteBooleanAlgebra D) (g : Generic M D) (m : Interpretation g κ θ), Frame V m
  minimum : Minimum M V κ θ
  cardinals : ∀ q ∈ ({ℵ₀,κ,θ,2 ^ κ} : Set Cardinal.{u}), segment M q ∈ V
  common : ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    AllAxes M V κ θ Rl ∧ ∃ C : ResultCode M V κ Rl, MissAll V κ θ M C

variable {P : Type u} [Preorder P] {e : Presentation P B} {H : FilterOn M P}

theorem receive (o : ClosedOps M B) (s : Nonempty (Sockets V (segment M ℵ₀)))
    (t : Evaluation e H κ θ) (u : V.Equiv (extension H))
    (h : IU1794.Extension.Internal.Ordinary.Result e H κ θ) :
    Receiver M V κ θ := by
  obtain ⟨G,m,l⟩ := t.witness
  have c : Frame V m := ⟨u.trans l.same,o⟩
  have min := minimum t u h
  have card (q) (hq : q ∈ ({ℵ₀,κ,θ,2 ^ κ} : Set Cardinal.{u})) : segment M q ∈ V :=
    PSet.subset_iff.mp min.old (t.cardinalObjects q hq)
  have real := (PSet.Mem.congr_right u).mpr h.sizes.realSet
  have full : FullSubsets V (segment M ℵ₀) (eval e H (Cantor B)) := by
    simpa only [FullSubsets,PSet.Mem.congr_right u] using h.sizes.reals
  have cont : SetBijection V (segment M κ) (eval e H (Cantor B)) := by
    simpa only [SetBijection,PSet.Mem.congr_right u] using h.sizes.continuum
  obtain ⟨C⟩ := codingOf c (card ℵ₀ (by simp)) (card κ (by simp)) real full cont s.some
  have ax := allAxes u t h
  exact ⟨⟨B,inferInstance,G,m,c⟩,min,card,_,real,full,cont,ax,C,missAll c C (card _ (by simp)) ax⟩

def ByOrdinary (e : Presentation P B) (κ θ : Cardinal.{u}) (b : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (b = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (b = true ∨ HasContinuum M (U M P g) κ → Receiver M (U M P g) κ θ)

theorem byOrdinary {b : Bool} (h : BySets e κ θ b)
    (a : ∀ᶠ M in club, ∀ H : FilterOn M P,
      Continuum e H κ → IU1794.Extension.Internal.Ordinary.Result e H κ θ) :
    ByOrdinary e κ θ b := by
  unfold ByOrdinary
  unfold BySets at h
  filter_upwards [h,a,closedOps (B := B),sockets e κ θ] with M hm ha o s
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,min⟩ := hm.2 g hg
  refine ⟨br,hc,fun hb => ?_⟩
  obtain ⟨H,_,t,u,_⟩ := br.same
  obtain ⟨G,m,l⟩ := t.witness
  exact receive o (s H G m l.toChart _ (min hb).old) t u
    (ha H ((real_test t u).mp (hb.elim (fun e => (hc e).1) id)))

theorem cohenOrdinary (h : IU1794.Extension.Internal.Ordinary.CohenCase κ θ) (b : BySets (regular (Add κ)) κ θ true) :
    ByOrdinary (regular (Add κ)) κ θ true := by
  apply byOrdinary b
  filter_upwards [h.2] with M hm H _
  exact (hm.2 H).2.2.2

theorem booleanOrdinary (h : BooleanCase B κ θ) (b : BySets (positive B) κ θ false) :
    ByOrdinary (positive B) κ θ false := by
  apply byOrdinary b
  filter_upwards [h.2] with M hm H
  exact (hm.2 H).2

open scoped Ordinal

theorem ordinary_receiver_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧ ByOrdinary (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ ByOrdinary (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ ByOrdinary (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_sets_17_9_4.{u}
  constructor
  · intro h
    obtain ⟨k,s⟩ := jump h
    exact ⟨k,cohenOrdinary k s⟩
  intro κ hk hs hc
  obtain ⟨b,k,s⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,k,cohenOrdinary k s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,booleanOrdinary a t⟩

end IU1795.Ordinary
end
