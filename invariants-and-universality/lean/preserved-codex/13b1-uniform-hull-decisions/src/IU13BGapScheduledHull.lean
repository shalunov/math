import IU13BGapLimitTrace

namespace IU13B1.Gap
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

variable {h : V.obj} {yes : Bool}
variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}

variable (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation M (Cross.graph (cut_order sys.iter.orderOn ct)) d A U f b π v W j K β μ R S D' T' σ)

include src trn in
theorem scheduled_hull [Countable V.obj] (lim : NoLast V t) (Q : V.obj) (hp : V.mem p' J)
    (ph : Pairing V h) (hx : real V x) (rj : Rejects (Cross.graph (cut_order sys.iter.orderOn ct)) h x p' σ yes) :
    let N := Cross.graph (cut_order sys.iter.orderOn ct)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ u,
      Next N A U W D' t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P L A₁ ∧ V.mem S A₁ ∧ V.mem T' A₁ ∧ V.mem p' A₁ ∧
      Contrary N h x p' T' yes U₁ f₁ ∧
      Refines (internalOrder (cut_order sys.iter.orderOn ct)) u p' ∧
      Reading.Master V N.carrier N.edges A₁ u ∧
      V.mem Q A₁ ∧ Locked V N.carrier Q A₁ f₁ V.empty ∧ CompleteAt N A₁ U₁ f₁ ∧
      ContainsTests V J L t A₁ ∧
      Calendar V J L S W A A₁ ∧ Timely V J L A₁ u t ∧
      ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ u i := by
  intro N
  obtain ⟨ls,args,vc⟩ := veto N hx ph trn.realName.word rj
  obtain ⟨rules,lh⟩ := lift_forms
  obtain ⟨z,res⟩ := Supports.resolve V N.carrier N.edges
  obtain ⟨T₀,R₀,v₀,b₀,tab⟩ := baseData V N.carrier Q
  obtain ⟨_,z',tb⟩ := book V J L t
  obtain ⟨ds,map,data⟩ := decisions V J L S W A
  let params := ds :: p' :: S :: T' :: z :: V.power N.carrier :: z' :: [Q,T₀,R₀,v₀,b₀] ++ args
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nxt,rd,_,inc⟩ :=
    Hulls.second src sys ct trn.realName.size σ (Supports.forms (Causal.missed :: (rules ++ ls))) params
  obtain ⟨_,_,high⟩ := nxt.high
  have c := nxt.data.collapse
  have lp := lh high c.hull (fun p m => by simp [Supports.forms,m]) nxt.data.old nxt.data.edges
  have mp := inc p' (by simp [params])
  have mt := inc T' (by simp [params])
  have decision := vc c high.transitive (fun _ m => by simp [Supports.forms,m])
    (fun _ k => inc _ (by simp [params,k])) nxt.data.old nxt.data.edges mp mt
  have lock := lock_any c high.transitive (by simp [Supports.forms]) tab
    (fun x a => inc _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left args a)))))))))
  have stable := completeness N high.transitive c nxt.data.old nxt.data.edges
    (inc _ (by simp [params])) res (inc _ (by simp [params]))
  have open' := includes_tests c high.transitive (by simp [Supports.forms]) tb (inc _ (by simp [params]))
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ src.spine.short
  obtain ⟨u,up,m,tim⟩ := before_limit sys ct ht lim rd src.spine.positive hp mp
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,nxt,rd,inc _ (by simp [params]),mt,mp,decision,
    up,m,inc _ (by simp [params]),lock,stable,open',?_,tim,short_windows sys ct src.spine.short lp m⟩
  intro p pa
  exact ⟨_,Causal.lookup c high.transitive (by simp [Supports.forms]) map
    (inc _ (by simp [params])) (nxt.covers.1 _ pa) pa,data _ pa⟩



end IU13B1.Gap
