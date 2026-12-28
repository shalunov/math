import IU13BSlotsFragment

namespace IU13B1.Matched
open IU13B1.Slots IU13B1.PrefixFilter
open IU13B1.Stretch IU13B1.BranchLift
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


open IU13B1.Motion IU13B1.Sparse IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}

variable {P₁ Q₁ A₁ ξ₁ σ₁ ξ₀ W₁ B₁ h₁ I₁ R₁ L₁ π₁ τ₁ j₁ d₁ : (s₀.world g).obj}
  (o₀ : Desk A₀ T₀ I₁ P₁ Q₁ S₀) (m₀ : Frame A₀ P₁ Q₁ R₁ L₁)
  (m : Mounted s₀ X Y U H)
  (d' : Decoded (s₀.world g) yes θ a₁ x₀ z₁ T₀ C' E₀ r₀ D₀ f₀ U₀ y₀ t₀)
  (jt : Restriction (s₀.world g) C' E₀ ξ₀ W₁ B₁ j₁)
  (sl : Slots.Table (s₀.world g) W₁ B₁ R₁ L₁ h₁)
  (ne : (s₀.world g).mem ξ₁ R₁)
  (ch : Checks (s₀.world g) T₀ C' E₀ σ₁)
  (ht : (s₀.world g).mem σ₁ T₀) (hb : (s₀.world g).mem σ₁ (s₀.world g).omegaTwo)
  (bs : (s₀.world g).mem B₁ T₀) (ps : (s₀.world g).mem j₁ T₀) (hs : (s₀.world g).mem h₁ T₀)
  (ws : (s₀.world g).mem W₁ T₀)
  (rs : (s₀.world g).mem R₁ T₀) (ls : (s₀.world g).mem L₁ T₀)
  (entry : GraphRows (s₀.world g) C' j₁ h₁ f₀)
  (rd : Motion.Matrix (s₀.world g) C' d₁ π₁ τ₁ y₀)
  (dom : (s₀.world g).Map d₁ (s₀.world g).omega A₁)
  (rx : real (s₀.world g) x₀) (ry : real (s₀.world g) z₁)
  (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁)


include i d₀ o₀ m₀ m d' jt sl ne ch ht hb bs ps hs ws rs ls entry rd dom rx ry graph

/-- The same quotient name realizes the decoded filter at all internal
cuts and supplies the evaluated sign, real, all its digits and the
original graph. The prefix table allows an absent first coordinate. -/
theorem actual [Countable V.obj] :
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
    ∃ η F p W, Represents B R₁ η F ∧ K.mem p Y₀ ∧
      (∀ {Z}, ∀ z : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z,
       p ∈ Z →
       let I := Pull K R₁ η Z
       Induced K T₀ R₁ L₁ I ∧ (∃ y ∈ I, Leans K h₁ L₁ (K.app j₁ t₀) y) ∧
       (∃ Y, Generic (tripleOrder A₀) Y ∧ I = Motion.View K R₁ Y) ∧
       ∃ J', Visible (checkInclusion B z) (z.name W) J' ∧
         Induced K T₀ C' E₀ J' ∧ t₀ ∈ J' ∧ Motion.View K W₁ J' = Slots.Active K W₁ h₁ I ∧
         Coherent (checkInclusion B z) T₀ C' E₀ σ₁ J' ∧
         Ask B z yes (translated B W r₀) (translated B W D₀) f₁
           (translated B W U₀) (translated B W y₀) x₀ z₁ ∧
         real (extension B z) (z.name (translated B W y₀)) ∧
         ∀ n, K.mem n K.omega → (z.mem (check B z n) (z.name (translated B W y₀)) ↔
           Scan K π₁ τ₁ (Stream K d₁ J') n)) ∧
      AtFull s₀ g k d₀ i yes (translated B W r₀) (translated B W D₀) f₁
        (translated B W U₀) (translated B W y₀) x₀ z₁ := by
  intro K e B
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨η,p,a₀,u⟩ := master s₀ g A₀ k d₀ i v o₀ m₀ m d' (j₁ := j₁) sl ne rs ls
  obtain ⟨F,h⟩ := represents B R₁ η
  have hd := d'
  obtain ⟨tr,_,_,_,_,_,hc,he,_,_,_,_,_,_,_,ord,_⟩ := hd
  obtain ⟨cp,sep,coh⟩ := Slots.process ch tr hc he ht hb ws bs ps rs ls hs ord
  obtain ⟨q,W,r,j⟩ := Slots.cone sl jt B tr d'.2.1 ws (Stretch.condition d') cp sep (p := p)
    (ρ := η) a₀ (fun z l => ⟨(u z l).1,(u z l).2.1⟩)
  have ask {Z} (z : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z)
      (l : q ∈ Z) : Ask B z yes (translated B W r₀) (translated B W D₀) f₁
         (translated B W U₀) (translated B W y₀) x₀ z₁ := by
    obtain ⟨J',vis,ind,tm,img⟩ := j z l
    obtain ⟨h₀,gr,sgn⟩ := d'.value ind vis tm
    obtain ⟨c,b,a₂,l'⟩ := Slots.graph_at jt img vis tm ind entry gr
    obtain ⟨p',_,t,j',w₁,r'⟩ := (u z (z.weaker _ l _ r)).2.2.1 _ a₂
    have xy := (graph z _ _ rx ry).mpr ⟨_,j',(slot_iff s₀ g p' _ _).mpr ⟨t,_,_,_,w₁,r',l'⟩⟩
    unfold Ask
    simp only [name_translated B z]
    exact ⟨h₀,xy,sgn⟩
  refine ⟨η,F,q,W,h,r.1,?_,?_⟩
  · intro Z z l I
    obtain ⟨a₂,b₂,_,c₂⟩ := u z (z.weaker _ l _ r)
    obtain ⟨J',vis,ind,tm,img⟩ := j z l
    refine ⟨a₂,b₂,c₂,_,vis,ind,tm,img,coh _ _ _ _ vis ind,ask z l,?_⟩
    simp only [name_translated B z]
    exact read_matrix vis tm ind dom rd
  obtain ⟨Z,z,l⟩ := generate _ r.1
  exact (at_full s₀ g k d₀ i v _ _ _ _ _ _ _ _).mp ((can_iff B _ _ _ _ _ _ _ _).mpr
    ⟨Z,z,ask z l⟩)


end IU13B1.Matched
