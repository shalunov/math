import IU11121Choice
/-! Internal initial ordinals from the ordinary set axioms. No distinguished
cardinals are used in the construction. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048
open IU16410 IU16410.CohenRealization IU16410.CohenRealization.Weak
namespace IU11121.Extension
variable {M : Sets.{0}}

structure Basic (M : Sets.{0}) : Prop extends Weak.Fragment M where
  power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  om : M.Card M.omega
  wellorder : ∀ a, ∃ b, M.Ordinal b ∧ M.Equinum a b

theorem inverse (L : Fragment M) {a b : M.obj} (ab : M.Equinum a b) : M.Equinum b a := by
  obtain ⟨f,h,fi,fo⟩ := ab
  let r : Weak.Relation M := fun s y x => M.atPair (s 0) x y
  have d : Weak.Coded M r := fun ι y x => D.atPair L.toValOperations (ι 0) x y
  have tot (y) (hy : M.mem y b) : ∃! x, r (env f) y x := by
    obtain ⟨x,hx,e⟩ := fo y hy
    subst y
    refine ⟨x,(h.2 x hx).2,?_⟩
    intro z hz
    have t := weak_map_fields L.toValOperations h hz
    exact fi _ _ t.1 hx t.2.2
  obtain ⟨g,hg,c⟩ := functional_graph L b a d (env f) tot
    (fun _ _ _ e => (weak_map_fields L.toValOperations h e).1)
  have m := hg.toMap L.toValOperations
  have rev (y) (hy : M.mem y b) : M.app f (M.app g y) = y :=
    (weak_map_fields L.toValOperations h ((c y hy _).mp (m.2 y hy).2)).2.2
  refine ⟨g,m,fun x y hx hy e => (rev _ hx).symm.trans
    ((congrArg (M.app f) e).trans (rev _ hy)),fun x hx => ?_⟩
  exact ⟨_,(h.2 x hx).1,hg.app_eq L.toValOperations ((c _ (h.2 x hx).1 _).mpr (h.2 x hx).2)⟩

theorem dOrd (M : Sets.{0}) (a : Nat) : D M (fun s => M.Ordinal (s a)) := by
  unfold Sets.Ordinal Sets.isTrans
  weak16410

theorem dEqnum (L : ValOperations M) (a b : Nat) : D M (fun s => M.Equinum (s a) (s b)) := by
  have d : D M (fun s => ∃ f, Weak.Graph M (s a) (s b) f ∧
      (∀ x y z, M.atPair f x z → M.atPair f y z → x = y) ∧
      ∀ y, M.mem y (s b) → ∃ x, M.atPair f x y) := by
    apply D.some
    apply D.both (D.graph L (a+1) (b+1) 0)
    repeat first | apply D.atom | apply D.equal | apply D.atPair L | apply D.both | apply D.imp | apply D.every | apply D.some
  apply d.congr
  intro s
  constructor
  · rintro ⟨f,h,fi,fo⟩
    have m := h.toMap L
    refine ⟨f,m,fun x y hx hy e => fi x y _ (m.2 _ hx).2 (e.symm ▸ (m.2 _ hy).2),?_⟩
    intro y hy
    obtain ⟨x,xy⟩ := fo y hy
    exact ⟨x,(h.fields L xy).1,h.app_eq L xy⟩
  · rintro ⟨f,m,fi,fo⟩
    refine ⟨f,⟨?_,?_⟩,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,e⟩ := m.1 t ht
      exact ⟨x,_,hx,(m.2 _ hx).1,e⟩
    · exact fun x hx => ⟨_,(m.2 _ hx).2,fun _ p => (weak_map_fields L m p).2.2.symm⟩
    · intro x y z xz yz
      have u := weak_map_fields L m xz
      have v := weak_map_fields L m yz
      exact fi x y u.1 v.1 (u.2.2.trans v.2.2.symm)
    · intro y hy
      obtain ⟨x,hx,e⟩ := fo y hy
      exact ⟨x,e ▸ (m.2 x hx).2⟩

theorem dCard (L : ValOperations M) (a : Nat) : D M (fun s => M.Card (s a)) :=
  (dOrd M a).both (D.every ((D.atom M 0 (a+1)).imp (dEqnum L 0 (a+1)).neg))

theorem initial (L : Basic M) (a : M.obj) : ∃ b, M.Card b ∧ M.Equinum a b := by
  obtain ⟨b,hb,ab⟩ := L.wellorder a
  have law := L.toFragment
  obtain ⟨T,t⟩ := cut law (M.succ b) (env a) _ (dEqnum L.toValOperations 0 1)
  have read (x) : M.mem x T ↔ M.mem x (M.succ b) ∧ M.Equinum x a := t x
  obtain ⟨c,hc,minc⟩ := L.foundation T (nonempty_ne law ((read b).mpr
    ⟨(weak_mem_succ law b b).mpr (.inr rfl),inverse law ab⟩))
  obtain ⟨cb,ca⟩ := (read c).mp hc
  have oc : M.Ordinal c := by
    rcases (weak_mem_succ law _ _).mp cb with sub|rfl
    · exact ⟨hb.2.1 _ sub,fun _ h => hb.2.1 _ (hb.1 _ sub _ h),
        fun x y hx hy => hb.2.2 x y (hb.1 _ sub _ hx) (hb.1 _ sub _ hy)⟩
    · exact hb
  refine ⟨c,⟨oc,?_⟩,inverse law ca⟩
  intro x hx e
  apply minc x hx
  apply (read x).mpr
  refine ⟨(weak_mem_succ law _ _).mpr (.inl ?_),weak_equinum_trans law e ca⟩
  exact ((weak_mem_succ law _ _).mp cb).elim (fun h => hb.1 _ h _ hx) (fun h => h ▸ hx)

theorem diagonal (L : Basic M) (a : M.obj) : ∃ b, M.Card b ∧ ¬ M.sub b a := by
  obtain ⟨b,hb,f,h,inj,_⟩ := initial L (M.power a)
  refine ⟨b,hb,fun ba => ?_⟩
  have d : D M (fun s => ∃ y, M.atPair (s 1) y (s 0) ∧ ¬ M.mem (s 0) y) :=
    D.some ((D.atPair L.toValOperations 2 0 1).both (D.atom M 1 0).neg)
  obtain ⟨T,t⟩ := cut L.toFragment a (env f) _ d
  have read (x) : M.mem x T ↔ M.mem x a ∧ ∃ y, M.atPair f y x ∧ ¬ M.mem x y := t x
  have ht := (L.power_spec a T).mpr fun x hx => ((read _).mp hx).1
  have no : ¬ M.mem (M.app f T) T := by
    intro yes
    obtain ⟨_,y,e,ny⟩ := (read _).mp yes
    have u := weak_map_fields L.toValOperations h e
    exact ny ((inj y T u.1 ht u.2.2).symm ▸ yes)
  exact no ((read _).mpr ⟨ba _ (h.2 _ ht).1,T,(h.2 _ ht).2,no⟩)

end IU11121.Extension
