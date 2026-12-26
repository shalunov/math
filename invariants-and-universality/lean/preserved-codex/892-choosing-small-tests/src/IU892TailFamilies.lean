import IU892GlobalHits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

def TailOf (a F m w : X) : Prop := ∀ x, x ∈ₘ a ↔
    ∃ i E, i ∈ₘ w ∧ ¬ i ∈ₘ m ∧ Get F i E ∧ x ∈ₘ E

include Z in
theorem tail_family (hf : Graph F w) :
    ∃ T, Graph T w ∧ ∀ m a, Get T m a → TailOf a F m w := by
  obtain ⟨Y,r⟩ := Z.collect hf
  refine build Z w (fun v => TailOf (v sndV) (v (par F)) (v fstV) (v (par w)))
    (by unfold TailOf; apply D.all; apply D.iff; apply D.atom
        apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.neg
        apply D.atom; apply D.conj; apply D.Get; apply D.atom) ?_
  intro m _
  obtain ⟨a,h⟩ := Z.cut Y (fun v => ∃ i E, i ∈ₘ v (param w) ∧ ¬ i ∈ₘ v (param m) ∧
    Get (v (param F)) i E ∧ v arg ∈ₘ E)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.neg
        apply D.atom; apply D.conj; apply D.Get; apply D.atom)
  have u : TailOf a F m w := by
    intro x
    refine (h _).trans ⟨And.right,fun v => ⟨?_,v⟩⟩
    obtain ⟨i,E,iw,_,g,l⟩ := v
    exact (r _).mpr ⟨i,E,iw,g,l⟩
  exact ⟨a,u,fun b t => Z.ext fun x => (t x).trans (u x).symm⟩

include Z in
theorem tail_pad (hf : Graph F w) (t : TailOf a F m w) (hz : EmptySet z) :
    ∃ G, Graph G w ∧ SeqUnion a G w ∧
      ∀ i E, Get G i E → (i ∈ₘ m ∧ E = z) ∨ (¬ i ∈ₘ m ∧ Get F i E) := by
  obtain ⟨G,hG,r⟩ := build Z w (fun v =>
    (v fstV ∈ₘ v (par m) ∧ v sndV = v (par z)) ∨
    (¬ v fstV ∈ₘ v (par m) ∧ Get (v (par F)) (v fstV) (v sndV)))
    (by apply D.disj; apply D.conj; apply D.atom; apply D.eq
        apply D.conj; apply D.neg; apply D.atom; apply D.Get)
    (by intro i iw
        by_cases h : i ∈ₘ m
        · exact ⟨z,.inl ⟨h,rfl⟩,fun _ p => (p.resolve_right fun v => v.1 h).2⟩
        obtain ⟨E,g⟩ := hf.2.1 _ iw
        exact ⟨E,.inr ⟨h,g⟩,fun _ p => hf.2.2 _ _ _ (p.resolve_left fun v => h v.1).2 g⟩)
  change ∀ i E, Get G i E → (i ∈ₘ m ∧ E = z) ∨ (¬ i ∈ₘ m ∧ Get F i E) at r
  refine ⟨G,hG,fun x => (t x).trans ⟨?_,?_⟩,r⟩
  · rintro ⟨i,E,iw,q,g,u⟩
    obtain ⟨b,e⟩ := hG.2.1 _ iw
    exact ⟨i,b,iw,e,hf.2.2 _ _ _ g ((r _ _ e).resolve_left fun v => q v.1).2 ▸ u⟩
  rintro ⟨i,E,iw,e,u⟩
  obtain ⟨q,g⟩ := (r _ _ e).resolve_left fun v => hz _ (v.2 ▸ u)
  exact ⟨i,E,iw,q,g,u⟩

include Z in
theorem tail_relation (hf : Graph F w) (bo : ∀ j E, Get F j E → BorelRelation E c w)
    (t : TailOf a F m w) : BorelRelation a c w := by
  obtain ⟨p,hp⟩ := Z.product c c
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨G,g,u,q⟩ := tail_pad Z hf t hz
  refine ⟨p,hp,?_,fun s hs => hs.1.2.2.2.2 G a ⟨g,?_⟩ u⟩
  · intro x xa
    obtain ⟨i,E,_,_,e,h⟩ := (t x).mp xa
    obtain ⟨v,hv,k,_⟩ := bo _ _ e
    exact (hp _).mpr ((hv _).mp (k _ h))
  intro i E e
  rcases q _ _ e with ⟨_,rfl⟩|⟨_,f⟩
  · exact hs.1.2.2.1 p _ hs.1.2.1 (fun x => ⟨fun h => (hz x h).elim,fun h => (h.2 h.1).elim⟩)
  obtain ⟨v,hv,_,k⟩ := bo _ _ f
  obtain rfl := Z.ext (a:=v) (b:=p) (fun x => (hv x).trans (hp x).symm)
  exact k s hs

#print axioms tail_family
#print axioms tail_relation
end IU892Transfer
