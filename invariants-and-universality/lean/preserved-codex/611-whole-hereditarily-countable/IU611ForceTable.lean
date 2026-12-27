import IU611ForceRule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem Table.grow (h : Table M d t l f n g a v) (hs : M.mem s t) (no : ¬ M.mem s a)
    (prev : ∀ i, M.mem i t → Child M d s i → M.mem i a) :
    ∃ w, Table M d t l f n g (adjoin M s a) w := by
  obtain ⟨w,hw⟩ := edges t g (R:=fun i p => (M.mem i a ∧ M.atPair v i p) ∨
    (i = s ∧ Clause M d t l f n g v s p))
    (by apply L.D.binary;repeat' first | apply clauseD | foStep)
  have keep (i) (hi : M.mem i a) (p) (hp : M.mem p g) : M.atPair w i p ↔ M.atPair v i p := by
    rw [hw _ _ (h.1 _ hi) hp,and_iff_right hi]
    exact or_iff_left (fun k => no (k.1 ▸ hi))
  refine ⟨w,fun i e => (adjoinH.mp e).elim (h.1 _) (fun p => p.symm ▸ hs),fun i hi => ?_⟩
  have sub (j) (hj : M.mem j t) (e : Child M d i j) : M.mem j a := by
    rcases adjoinH.mp hi with k|rfl
    · exact (h.2 _ k).1 _ hj e
    exact prev _ hj e
  refine ⟨fun _ k e => adjoinH.mpr (.inl (sub _ k e)),?_⟩
  intro p hp
  rw [sameClause (w:=v) hp (fun j k e => keep j (sub _ k e))]
  rcases adjoinH.mp hi with k|rfl
  · exact (keep i k _ hp).trans ((h.2 _ k).2 _ hp)
  rw [hw _ _ hs hp,or_iff_right (fun p => no p.1),and_iff_right rfl]

theorem tableExists (tree : SyntaxTree M d t l f n) (g : M.obj) :
    ∃ v, Table M d t l f n g t v := by
  obtain ⟨a,ha⟩ := separate t (P:=fun i => ∃ b w, Table M d t l f n g b w ∧ M.mem i b)
    (by repeat' first | apply tableD | foStep)
  obtain ⟨v,hv⟩ := edges t g (R:=fun i p =>
    ∃ b w, Table M d t l f n g b w ∧ M.mem i b ∧ M.atPair w i p)
    (by apply L.D.binary;repeat' first | apply tableD | foStep)
  have part : Table M d t l f n g a v := by
    refine ⟨fun _ h => ((ha _).mp h).1,fun i hi => ?_⟩
    obtain ⟨it,b,w,k,ib⟩ := (ha _).mp hi
    have keep (j) (hj : M.mem j b) (p) (hp : M.mem p g) : M.atPair v j p ↔ M.atPair w j p := by
      rw [hv _ _ (k.1 _ hj) hp]
      constructor
      · rintro ⟨_,_,m,u,e⟩
        exact (m.agree tree k u hj hp).mp e
      exact fun e => ⟨_,_,k,hj,e⟩
    obtain ⟨e,r⟩ := k.2 _ ib
    refine ⟨fun _ hj c => (ha _).mpr ⟨hj,_,_,k,e _ hj c⟩,?_⟩
    intro p hp
    rw [keep i ib _ hp,r _ hp]
    exact sameClause hp (fun j hj c r hr => (keep j (e _ hj c) r hr).symm)
  have all (i) (hi : M.mem i t) : M.mem i a := by
    apply Classical.byContradiction
    intro no
    obtain ⟨m,h⟩ := separate t (P:=fun j => ¬ M.mem j a) (by repeat' foStep)
    have e := (h i).mpr ⟨hi,no⟩
    obtain ⟨s,hs,low⟩ := tree.2.2.2.2.1 m (fun _ l => ((h _).mp l).1)
      (fun k => z.empty_spec _ (k ▸ e))
    obtain ⟨st,not⟩ := (h _).mp hs
    obtain ⟨_,l⟩ := part.grow st not (fun _ hj c =>
      Classical.byContradiction fun k => low _ ((h _).mpr ⟨hj,k⟩) c)
    exact not ((ha _).mpr ⟨st,_,_,l,adjoinH.mpr (.inr rfl)⟩)
  exact ⟨v,fun _ h => h,fun _ hi => ⟨fun _ hj _ => hj,(part.2 _ (all _ hi)).2⟩⟩

end IU611.Fusion
