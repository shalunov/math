import PredicateGates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {F V C D L E B P : M.obj}

theorem Below.common (u : Below M B) (v : Below M P) :
    ∃ a, M.mem a M.K ∧ M.InfiniteCard a ∧ M.AtMost B a ∧ M.AtMost P a := by
  obtain ⟨a,ha,i,s⟩ := u.infinite
  obtain ⟨b,hb,j,t⟩ := v.infinite
  rcases M.laws.K_spec.1.1.1.2.2 _ _ ha hb with rfl|ab|ba
  · exact ⟨_,ha,i,s,t⟩
  · exact ⟨_,hb,j,ZFCModel.trans s (sub_bound (j.1.1.1 _ ab)),t⟩
  · exact ⟨_,ha,i,s,ZFCModel.trans t (sub_bound (i.1.1.1 _ ba))⟩

structure Calculus (M : ZFCModel.{0}) (X V F : M.obj) : Prop where
  space : ∀ x, M.mem x V ↔ M.Map x M.omega X
  top : M.mem V F
  sets : ∀ C, M.mem C F → M.sub C V
  gate : ∀ L E s C D Z, Links M L → Links M E → M.mem s M.omega → M.mem C F →
    M.mem D F → Gate M V M.empty (tag M L E s) C D Z → M.mem Z F

theorem semantic_hull (gch : M.GCH) (v : ∀ x, M.mem x V ↔ M.Map x M.omega X)
    (small : Below M B) (top : M.mem V B) (s : M.sub B (M.power V)) :
    ∃ F, M.sub B F ∧ Below M F ∧ Calculus M X V F := by
  obtain ⟨P,p,b⟩ := instructions M gch
  obtain ⟨R,r,e⟩ := gate_rules M V P (b _ _ _ (no_links M) (no_links M) M.laws.infinity.1.1)
  obtain ⟨k,hk,i,t,j⟩ := small.common p
  obtain ⟨F,c,u,a,l⟩ := r.hull i j t s
  have sub := fun x hx => (M.laws.power_spec _ _).mp (u x hx)
  refine ⟨F,c,⟨k,hk,a⟩,v,c _ top,sub,?_⟩
  intro L E m C D Z hl he hm hc hd g
  have hp := b _ _ _ hl he hm
  have sz : M.sub Z V := by
    obtain ⟨_,_,_,_,_,_,w⟩ := g
    exact fun _ h => ((w _).mp h).1
  exact l _ _ _ _ hp hc hd ((M.laws.power_spec _ _).mpr sz)
    (e _ _ _ _ hp (sub _ hc) (sub _ hd) sz g)

theorem Calculus.semantics (h : Calculus M X V F) : Semantics M X F :=
  fun _ hc _ hx => (h.space _).mp (h.sets _ hc _ hx)

theorem Calculus.neg (h : Calculus M X V F) (hc : M.mem C F) :
    ∃ Z, M.mem Z F ∧ ∀ x, M.mem x Z ↔ M.mem x V ∧ ¬ M.mem x C := by
  obtain ⟨Z,z⟩ := M.cut V (M.env C) (fun a => ¬M.mem (a 0) (a 1)) (by sets16410)
  change ∀ x, M.mem x Z ↔ M.mem x V ∧ ¬M.mem x C at z
  have one := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  refine ⟨Z,h.gate _ _ _ _ _ _ (no_links M) (no_links M) one hc hc
    ⟨_,_,_,_,rfl,rfl,fun x => (z _).trans (and_congr_right fun _ => ?_)⟩,z⟩
  exact ⟨fun n => .inr ⟨M.succ_ne _,n⟩,fun b =>
    b.elim (fun t => (M.succ_ne _ t.1).elim) And.right⟩

theorem Calculus.join (h : Calculus M X V F) (hc : M.mem C F) (hd : M.mem D F)
    (hl : Links M L) (he : Links M E) :
    ∃ Z, M.mem Z F ∧ ∀ x, M.mem x Z ↔ M.mem x C ∧ Project M L E D x := by
  obtain ⟨Z,z⟩ := M.cut C (push L (push E (M.env D)))
    (fun a => Project M (a 1) (a 2) (a 3) (a 0)) (by unfold Project Match; sets16410)
  change ∀ x, M.mem x Z ↔ M.mem x C ∧ Project M L E D x at z
  refine ⟨Z,h.gate _ _ _ _ _ _ hl he M.laws.infinity.1.1 hc hd
    ⟨_,_,_,_,rfl,rfl,fun x => (z _).trans ?_⟩,z⟩
  exact ⟨fun p => ⟨h.sets _ hc _ p.1,.inl ⟨rfl,p⟩⟩,fun p =>
    p.2.elim And.right (fun b => (b.1 rfl).elim)⟩

theorem Calculus.meet (h : Calculus M X V F) (hc : M.mem C F) (hd : M.mem D F) :
    ∃ Z, M.mem Z F ∧ ∀ x, M.mem x Z ↔ M.mem x C ∧ M.mem x D := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (M.env V) (fun a => a 0 = a 1) (by sets16410)
  change M.Rel M.omega M.omega L (fun i j => i = j) at l
  obtain ⟨Z,hz,z⟩ := h.join hc hd (L := L) l.1 (no_links M)
  refine ⟨Z,hz,fun x => (z _).trans (and_congr_right fun hx => ?_)⟩
  constructor
  · rintro ⟨y,hy,m,_⟩
    have a := h.semantics _ hc _ hx
    have b := h.semantics _ hd _ hy
    rw [map_unique a b (fun i hi => m i i _ _ ((l.2 _ _ hi hi).mpr rfl)
      (a.2 _ hi).2 (b.2 _ hi).2)]
    exact hy
  · intro d
    refine ⟨x,d,?_,empty_match _ _ _⟩
    intro i j a b p q r
    obtain rfl := ((domain_rel l _ _).mp p).2.2
    have u := h.semantics _ hc _ hx
    exact (map_at u q).symm.trans (map_at u r)

end IU1796.History
