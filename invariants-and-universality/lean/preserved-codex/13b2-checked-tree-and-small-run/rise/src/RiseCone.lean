import RiseSize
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

variable (M : Presentation O) {o₀ z₀ : V.obj}

theorem saturation (s : Mixed V φ₀ M.carrier M.edges o₀ z₀ y)
    (i : V.atPair y v p) (l : Refines O q p) : V.atPair y v q := by
  obtain ⟨X,_,r,_⟩ := s
  obtain ⟨w,t,a,b,d,u⟩ := (r _ _).mp i
  have f := (interpret_iff M _ _ l.2.1).mp u
  exact (r _ _).mpr ⟨_,_,a,b,(M.edge _ _).mpr (l.trans ((M.edge _ _).mp d)),
    (interpret_iff M _ _ l.1).mpr (IU11121.Forcing.monotone _ _ _ f l)⟩

def Cone (O : IU11121.Forcing.Order V.toSets) (p K : V.obj) :=
  ∀ t, V.mem t K ↔ Refines O t p

theorem cone_set (m : Universe V k χ H) (s : Mixed V φ₀ M.carrier M.edges o₀ z₀ y)
    (hy : V.mem y H) (i : V.atPair y u t) (e : Refines O p t) :
    ∃ K, V.mem K H ∧ Cone O p K := by
  obtain ⟨K,b⟩ := V.cut M.carrier (push M.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  have r : Cone O p K := fun x => (b x).trans ⟨fun w => (M.edge _ _).mp w.2,
    fun w => ⟨(M.valid _).mpr w.1,(M.edge _ _).mpr w⟩⟩
  have c := small_union m (small_union m hy)
  refine ⟨K,m.subset c ?_,r⟩
  intro x a
  have u := saturation M s i (((r _).mp a).trans e)
  exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,u,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem value_single (h : Generic O G) (j : Describes Condition φ₀)
    (s : SyntaxAll.Single V φ₀ M.carrier M.edges V.omega V.empty y)
    (W : Stock (extension M h)) (B : Presentation (tripleOrder W)) : h.name y = B.carrier := by
  obtain ⟨_,_,w,b,t⟩ := s
  exact evaluated M h j t w b B.carrier (fun z => (B.valid z).trans (condition W).symm)

theorem true_single [Countable V.obj] (d : Describes Condition φ₀) (hp : O.valid p)
    (ho : Checked V M.carrier V.omega o₀) (hz : Checked V M.carrier V.empty z₀)
    (ok : ∀ {G : Set V.obj} (h : Generic O G), p ∈ G →
      ∀ W : Stock (extension M h), ∀ B : Presentation (tripleOrder W), h.name w = B.carrier) :
    Interpret V M.edges (Arg V w o₀ z₀) φ₀ p := by
  apply (interpret_iff M _ _ hp).mpr
  apply force_actual d _ hp
  intro G h l
  let F := extension M h
  obtain ⟨W⟩ := stock_exists F
  obtain ⟨B⟩ := triple_presentation W
  apply (d F (h.name ∘ Arg V w o₀ z₀)).mpr
  change CutOut F (Condition F) (h.name w) (h.name o₀) (h.name z₀)
  rw [nat_name M h ho,zero_name M h hz,ok h l W B]
  exact cutoff.mpr (fun z => (B.valid z).trans (condition W).symm)

end IU13B2.Dyadic.InternalTree.Rise
