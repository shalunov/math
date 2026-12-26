import IU892LotteryCount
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

theorem submap (Z : ZF X) (h : MapTo f a b) (k : InjectiveOn f) (s : Sub v a) :
    ∃ g, MapTo g v b ∧ InjectiveOn g ∧ ∀ i x, Get g i x → Get f i x := by
  obtain ⟨g,l,t⟩ := Z.makeMap v b (fun e => Get (e (par f)) (e fstV) (e sndV))
    (by apply D.Get) (by
      intro i iv
      obtain ⟨x,m⟩ := h.total (s _ iv)
      exact ⟨x,⟨h.range m,m⟩,fun _ e => h.single e.2 m⟩)
  change ∀ i x, Get g i x → Get f i x at t
  exact ⟨g,l,fun i j x p q => k _ _ _ (t i x p) (t j x q),t⟩

theorem extend_rows (Z : ZF X) (h : Graph R n) (bor : ∀ i a, Get R i a → BorelSet a c w) :
    ∃ G, Graph G w ∧ (∀ i a, Get G i a → BorelSet a c w) ∧
      (∀ i a, i ∈ₘ n → Get G i a → Get R i a) := by
  obtain ⟨G,g,t⟩ := Grouped.build Z w (fun v => Get (v (par R)) (v fstV) (v sndV) ∨
      (¬ v fstV ∈ₘ v (par n) ∧ v sndV = v (par c)))
    (by apply D.disj; apply D.Get; apply D.conj; apply D.neg; apply D.atom; apply D.eq)
    (by intro i _
        by_cases m : i ∈ₘ n
        · obtain ⟨a,l⟩ := h.2.1 i m
          exact ⟨a,.inl l,fun _ v => h.2.2 _ _ _ (v.resolve_right (fun e => e.1 m)) l⟩
        exact ⟨c,.inr ⟨m,rfl⟩,fun _ v => (v.resolve_left (fun l => m (h.domain l))).2⟩)
  change ∀ i a, Get G i a → Get R i a ∨ (¬ i ∈ₘ n ∧ a = c) at t
  refine ⟨G,g,?_,fun _ _ m p => (t _ _ p).resolve_right (fun v => v.1 m)⟩
  intro i a e
  rcases t _ _ e with u|⟨_,rfl⟩
  · exact bor _ _ u
  exact ⟨BM.sub_refl _,fun _ p => p.1.2.1⟩

theorem fixed_coin_count {n q : N B} (hF : PowerOf F T q.v)
    (g : MapTo f n.v F) (inj : InjectiveOn f) (onto : ∀ x, x ∈ₘ F → ∃ i, Get f i x)
    (hR : Graph R n.v) (hc' : PowerOf c w b) (hT : PowerOf T k b)
    (r : ∀ i p a, Get f i p → Get R i a → Unary a p z c)
    (yc : y ∈ₘ c) :
    ∃ K, (∀ i a, Get R i a → y ∈ₘ a → i ∈ₘ K) ∧
      ∃ p : N B, CardAs p.v K ∧ times p q ≤ n := by
  obtain ⟨K,o⟩ := Z.cut n.v (fun e => ∃ a, Get (e (param R)) (e arg) a ∧ e (param y) ∈ₘ a)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  change ∀ i, i ∈ₘ K ↔ i ∈ₘ n.v ∧ ∃ a, Get R i a ∧ y ∈ₘ a at o
  have sub : Sub K n.v := fun _ u => ((o _).mp u).1
  obtain ⟨p,pw,cp⟩ := Avoid.card_subset Z hw n.ok sub
  refine ⟨K,fun _ _ h u => (o _).mpr ⟨hR.domain h,_,h,u⟩,⟨p,pw⟩,cp,?_⟩
  by_cases ne : ∃ i, i ∈ₘ K
  · obtain ⟨i,m⟩ := ne
    obtain ⟨a,e,ya⟩ := ((o _).mp m).2
    obtain ⟨u,h⟩ := g.total (sub _ m)
    obtain ⟨_,x,v,l⟩ := (r i u a h e y).mp ya
    have xt := ((hF _).mp (g.range h)).1.domain v
    obtain ⟨f',g',k',t⟩ := submap Z g inj sub
    obtain ⟨P,gp⟩ := Z.product K q.v
    refine cards_le Z hw (cards_times Z hw ⟨p,pw⟩ q cp (card_identity Z _) gp) ⟨f,g,inj,onto⟩
      (single_slot Z (z:=z) hF g' k' ?_ xt gp)
    intro j a' h'
    obtain ⟨Y,e',yY⟩ := ((o _).mp (g'.1.domain h')).2
    obtain ⟨_,x',v',l'⟩ := (r _ _ _ (t _ _ h') e' y).mp yY
    have xt' := ((hF _).mp (g'.range h')).1.domain v'
    have X := ((hT _).mp xt).1
    have Y' := ((hT _).mp xt').1
    have eq : x' = x := Z.ext fun i =>
      ⟨prefixes_sub Z Y' X ((hc' _).mp yc).1.2.2 l' l (BM.sub_refl _) i,
        prefixes_sub Z X Y' ((hc' _).mp yc).1.2.2 l l' (BM.sub_refl _) i⟩
    exact eq ▸ v'
  have c0 := empty_card (zero_empty Z hw) (a:=K) (fun i t => ne ⟨i,t⟩)
  have eq := cards_eq Z hw (i:=⟨p,pw⟩) cp c0
  rw [eq,time_zero]
  exact IU823FO.zle _

#print axioms fixed_coin_count
end IU892Transfer
