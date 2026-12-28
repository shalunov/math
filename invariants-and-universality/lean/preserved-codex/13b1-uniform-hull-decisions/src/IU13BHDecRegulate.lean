import IU13BHDecUniform

namespace IU13B1.HullDecisions
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P L A)
include sys ct ht lim rd in
theorem uniform_regulate [Countable V.obj] (ti : V.mem i t) (ia : V.mem i A)
    (ci : Cut V P i Q) (nb : Reading.Master V Q L A b)
    (prepared : Prepared V P L A i b) (request : Front V P Q L A i b F)
    (split : Distinguishes V P L A i F) :
    ∃ q, Regulated (cut_order sys.iter.orderOn ct) A q t ∧ UniformAt (cut_order sys.iter.orderOn ct) A t q ∧
      Bank13B2.Prefix V q i b ∧ Tracks V J L t q F := by
  let ordr := cut_order sys.iter.orderOn ct
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub := V.laws.omegaTwo_spec.1.1.1 _ ht
  have progress : Advances V P L A t :=
    fun x y xv xa yv ya => all_cuts sys rd x y (sub x xv) xa (sub y yv) ya
  obtain ⟨_,mp,dom,cl,_,cp,_,ls,ret,w,w₀,w₁⟩ := id rd
  obtain ⟨B,f,g,h,tr,gu,p₀,sep,i₀,b₀,F₀⟩ := distinguished_trail sys.iter o sub progress ret mp w₀ cp w₁
    (show Tile V P L A t i b F from ⟨ti,ia,Q,ci,nb,request⟩) prepared split
  obtain ⟨q,mq,th,paths⟩ := join_route sys.iter o ct tr
  have u (k) (l : V.mem k V.omega) := (paths k l).1
  have time := covered sys ct ht lim rd w₁ tr gu mq th u
  have master := occupy sys o sub (.inl ht) cl lim w₁ dom tr gu ct ls mq th u
  have stable := preserve_times sys.iter o tr w₁ p₀ u ct mq time
  have cs (k) (kt : V.mem k t) (R) (cr : Cut V J k R) : Cut V P k R := fun y => (cr y).trans ⟨fun w => ⟨((ct _).mp w.1).1,w.2⟩,
      fun w => ⟨(ct _).mpr ⟨w.1,early_mono (o.1 _ kt) w.2⟩,w.2⟩⟩
  refine ⟨q,⟨(master_graph ordr (Cross.graph ordr)).mpr master,time,?_,
    fun _ k a lim _ cr => stable _ (.inl k) a lim _ (cs _ k _ cr)⟩,
    uniform sys ct ht lim rd w₁ tr gu sep th u,?_,?_⟩
  · intro k kt
    refine window_of_prompt ordr (cut_projection sys.iter o ct) (sub _ kt) master ?_
    intro R cr X xa dense
    obtain ⟨x,_,s⟩ := earlier_prompt sys ct ht lim rd w₁ tr gu mq th u kt (cs _ kt _ cr) xa dense
    exact ⟨x,s⟩
  · rw [←i₀,←b₀]; exact u _ V.laws.infinity.1.1
  rw [←F₀]
  exact Rise.preserve sys o sub cl lim w₁ dom tr gu ct th V.laws.infinity.1.1

include sys ct ht lim rd in
theorem uniform_continue [Countable V.obj]
    (ti : V.mem i t) (ia : V.mem i A) (ci : Cut V P i Q)
    (nb : Reading.Master V Q L A b) (prepared : Prepared V P L A i b)
    (mp : V.mem p J) (pa : V.mem p A) (fits : Rise.Fits V L i b p) :
    let ordr := cut_order sys.iter.orderOn ct
    ∃ q, Regulated ordr A q t ∧ UniformAt ordr A t q ∧ Bank13B2.Prefix V q i b ∧ Refines (internalOrder ordr) q p := by
  intro ordr
  obtain ⟨pm,ep⟩ := (ct _).mp mp
  obtain ⟨F,request,base⟩ := one_front nb (cut_order sys.iter.orderOn ci) pm pa fits
  have split : Distinguishes V P L A i F := by
    have fixed (x d) (e : V.atPair F x d) : d = p := by
      obtain ⟨k,l,_⟩ := request.1 _ _ e
      exact request.2.1 _ _ _ _ e base ⟨_,k,(cut_order sys.iter.orderOn ci).refl _ k,l⟩
    intro x d y r fx fy ne
    exact (ne ((fixed _ _ fx).trans (fixed _ _ fy).symm)).elim
  obtain ⟨q,m,u,pr,track⟩ := uniform_regulate sys ct ht lim rd ti ia ci nb prepared request split
  have valid := ((Cross.graph ordr).valid _).mp m.1.1
  have qm := ((ct _).mp valid).1
  have e := V.laws.omegaTwo_spec.1.1.1 _ ht _ ti
  have qb := (sys.iter.projections.restrict _ e _ _ qm pr).2.1
  obtain ⟨x,k,r⟩ := track _ _ base _ valid (sys.iter.orderOn.refl _ qm) qb
  obtain rfl := eq_pre k (earlier_prefix sys.iter pm ep)
  exact ⟨q,m,u,pr,valid,mp,r⟩


end IU13B1.HullDecisions
