import IU13BWordUp
import IU13BLFits

/-! Every internal packet in the extension has a ground preimage.
For the binary coordinates we use the zero fibres of finite natural words. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M E : ZFCModel.{0}}

theorem characteristic_word (E : ZFCModel.{0}) (n s : E.obj) :
    ∃ f, E.Map f n E.omega ∧ ∀ i, E.mem i n → (E.mem i s ↔ E.atPair f i E.empty) := by
  obtain ⟨f,r⟩ := E.relate n E.omega (push s (push E.empty (E.env (E.succ E.empty))))
    (fun x => (E.mem (x 0) (x 2) ∧ x 1 = x 3) ∨ (¬ E.mem (x 0) (x 2) ∧ x 1 = x 4))
    (by int16410)
  change E.Rel n E.omega f (fun i z =>
    (E.mem i s ∧ z = E.empty) ∨ (¬ E.mem i s ∧ z = E.succ E.empty)) at r
  have zero := E.laws.infinity.1.1
  have one := E.laws.infinity.1.2 _ zero
  have m : E.Map f n E.omega := by
    refine (r.map ?_).1
    intro i _
    rcases Classical.em (E.mem i s) with h|h
    · refine ⟨_,zero,.inl ⟨h,rfl⟩,?_⟩
      rintro _ _ (⟨_,t⟩|⟨k,_⟩)
      · exact t
      · exact (k h).elim
    · refine ⟨_,one,.inr ⟨h,rfl⟩,?_⟩
      rintro _ _ (⟨k,_⟩|⟨_,t⟩)
      · exact (h k).elim
      · exact t
  refine ⟨f,m,fun i hi => ?_⟩
  rw [r.2 i _ hi zero]
  exact ⟨fun h => .inl ⟨h,rfl⟩,fun h => h.elim And.left (fun k => (E.succ_ne _ k.2.symm).elim)⟩

variable (e : Inclusion M E) {k n : M.obj} {s t p q z i : E.obj}

theorem word_preimage (hn : M.mem n M.omega) (m : E.Map p (e.j n) E.omega) :
    ∃ f, M.Map f n M.omega ∧ e.j f = p := by
  obtain ⟨F,w,_⟩ := count_words M
  have nh : E.mem (e.j n) E.omega := by rw [← e.natural,e.mem]; exact hn
  obtain ⟨f,hf,rfl⟩ := (e.members _ _).mp ((words_image e w p).mpr ⟨_,nh,m⟩)
  obtain ⟨l,_,g⟩ := (w _).mp hf
  obtain rfl := e.inj _ _ (word_domain m (word_map_image e g))
  exact ⟨f,g,rfl⟩

theorem binary_preimage (hn : M.mem n M.omega) (h : E.sub s (e.j n)) :
    ∃ a, M.sub a n ∧ e.j a = s := by
  obtain ⟨g,m,b⟩ := characteristic_word E (e.j n) s
  obtain ⟨f,_,rfl⟩ := word_preimage e hn m
  obtain ⟨a,w⟩ := M.cut n (push f (M.env M.empty))
    (fun x => M.atPair (x 1) (x 0) (x 2)) (by int16410)
  change ∀ i, M.mem i a ↔ M.mem i n ∧ M.atPair f i M.empty at w
  have c (i) (hi : M.mem i n) : E.mem (e.j i) s ↔ M.atPair f i M.empty := by
    rw [b _ ((e.mem _ _).mpr hi),← e.zero,e.graph]
  refine ⟨a,fun i ha => ((w _).mp ha).1,E.laws.ext _ _ ?_⟩
  intro j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hj
    obtain ⟨l,r⟩ := (w _).mp hi
    exact (c _ l).mpr r
  · intro hj
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp (h _ hj)
    exact (e.mem _ _).mpr ((w _).mpr ⟨hi,(c _ hi).mp hj⟩)

theorem packet_preimage (h : Packet E E.omega i s t p q z) :
    ∃ n a b f g u, Packet M M.omega n a b f g u ∧
      e.j n = i ∧ e.j a = s ∧ e.j b = t ∧ e.j f = p ∧ e.j g = q ∧ e.j u = z := by
  have hi := h.1
  rw [← e.natural] at hi
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨a,ha,rfl⟩ := binary_preimage e hn h.2.1
  obtain ⟨b,hb,rfl⟩ := binary_preimage e hn h.2.2.1
  obtain ⟨f,hf,rfl⟩ := word_preimage e hn h.2.2.2.1
  obtain ⟨g,hg,rfl⟩ := word_preimage e hn h.2.2.2.2.1
  refine ⟨n,a,b,f,g,_,⟨hn,ha,hb,hf,hg,_,_,_,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [e.ordered,e.ordered,e.ordered,e.ordered]
  exact (packet_eq h).symm

theorem numbering_image (N : Numbering M k) : Numbering E (e.j k) := by
  obtain ⟨T,m,inj,d⟩ := N
  refine ⟨e.j T,word_map_image e m,inj_image e m inj,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨_,_,_,_,_,h⟩ := (d _).mp hu
    exact ⟨_,_,_,_,_,packet_image e h⟩
  · rintro ⟨_,_,_,_,_,h⟩
    obtain ⟨n,a,b,f,g,u,t,_,_,_,_,_,rfl⟩ := packet_preimage e h
    exact (e.mem _ _).mpr ((d u).mpr ⟨n,a,b,f,g,t⟩)

end IU13B.ModelBT.Wadge.Projective
