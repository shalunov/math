import IU13BWideFull

namespace IU13B1.Wide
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
open IU13B1.Supports IU13B1.Motion IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}
variable {H₀ h₀ l₀ l₁ b₁ U₁ τ₁ K₁ t₁ : (s₀.world g).obj}

open IU13B1.Slots IU13B1.PrefixFilter IU13B1.Stretch IU13B1.BranchLift
variable {P₁ Q₁ A₁ ξ₁ σ₁ ξ₀ W₁ B₁ h₁ I₁ R₁ L₁ π₁ j₁ d₁ : (s₀.world g).obj}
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
  (rx : real (s₀.world g) x₀) (ry : real (s₀.world g) z₁)
  (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁)


include o₀ m₀ m d' jt sl ne ch ht hb bs ps hs ws rs ls entry rx ry graph in
theorem mounted [Countable V.obj]
    (u : Applies s₀ g k d₀ i v h₀ l₀ t₁ K₁ f₁ U₁ b₁ τ₁ T₀ C' E₀ r₀ y₀ t₀ U₀ x₀ z₁ yes) :
    let M := s₀.world g
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
    ∃ A l' q W, M.Map l' M.omega A ∧ M.mem q Y₀ ∧
      ∀ {Z}, ∀ z : Generic (internalOrder (tail_order (checkInclusion s₀.site (s₀.before g))
        (cut_order s₀.it.orderOn k) v)) Z, q ∈ Z →
        let j := checkInclusion B z
        let N := extension B z
        let rd := fun a => z.name (translated B W a)
        ∃ I, Visible j (z.name W) I ∧ Induced M T₀ C' E₀ I ∧ t₀ ∈ I ∧
          Coherent j T₀ C' E₀ σ₁ I ∧ Decode.Correct j (z.name W) h₀ U₀ y₀ x₀ ∧
          N.atPair (z.name f₁) (j.j x₀) (j.j z₁) ∧
          (Test M Y₀ l₀ l' Z I ↔ rd r₀ = z.name t₁) ∧
          (Test M Y₀ l₀ l' Z I →
            rd y₀ = z.name b₁ ∧ rd y₀ = z.name τ₁ ∧
            Ask B z yes t₁ K₁ f₁ U₁ b₁ x₀ z₁ ∧
            AtFull s₀ g k d₀ i yes t₁ K₁ f₁ U₁ b₁ x₀ z₁) := by
  intro M B
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨A,l',map,correct,full⟩ := u
  obtain ⟨η,p,a₀,master⟩ := Matched.master s₀ g A₀ k d₀ i v o₀ m₀ m d' (j₁ := j₁) sl ne rs ls
  have hd := d'
  obtain ⟨tr,_,_,_,_,_,hc,he,_,_,_,_,_,_,_,ord,_⟩ := hd
  obtain ⟨cp,sep,coh⟩ := Slots.process ch tr hc he ht hb ws bs ps rs ls hs ord
  obtain ⟨q,W,r,j⟩ := Slots.cone sl jt B tr d'.2.1 ws (Stretch.condition d') cp sep
    (p := p) (ρ := η) a₀ (fun z l => ⟨(master z l).1,(master z l).2.1⟩)
  refine ⟨A,l',q,W,map,r.1,?_⟩
  intro Z z l ι N rd
  obtain ⟨I,vis,ind,tm,img⟩ := j z l
  have gr := (d'.value ind vis tm).2.1
  obtain ⟨_,_,a₂,tag⟩ := Slots.graph_at jt img vis tm ind entry gr
  obtain ⟨p',_,t,j',w₁,r'⟩ := (master z (z.weaker _ l _ r)).2.2.1 _ a₂
  have xy := (graph z _ _ rx ry).mpr ⟨_,j',(slot_iff s₀ g p' _ _).mpr ⟨t,_,_,_,w₁,r',tag⟩⟩
  obtain ⟨e,gate⟩ := full z W I ind vis tm
  refine ⟨I,vis,ind,tm,coh _ _ _ _ vis ind,correct _ _ _ _ ind vis tm,xy,e,?_⟩
  intro good
  obtain ⟨_,b,t,ask⟩ := gate good
  exact ⟨b,t,ask xy⟩

end IU13B1.Wide
