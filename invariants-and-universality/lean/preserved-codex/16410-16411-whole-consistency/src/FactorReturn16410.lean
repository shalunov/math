import PivotAway16410

/-! A long alternating column cannot evaluate into either factor.
The checked exterior marker on the penultimate scan matters as well
as the marker on the final scan. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A C D E n w tags f g h p i : M.obj}

theorem crossed_letter (B : SignedGroupChart M A) (L : SignedGroupChart M C)
    (R : SignedGroupChart M D) (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    {l j a : M.obj} (m : ExteriorMark M B.letters L.letters n l j a) :
    ¬M.mem (M.ordered n l) R.group.carrier := by
  intro hr
  have r := (code_read.mp ((R.word_iff _).mp hr)).2.1
  have ae := (pair_domain r m.read).2
  obtain ⟨x,t,hx,ht,eq⟩ := (L.signed.letters _).mp m.factor
  have y := ((literal_signed_letter_iff R.signed).mp (eq ▸ ae)).1
  exact m.exterior (eq.symm ▸ (literal_signed_letter_iff B.signed).mpr ⟨overlap _ hx y,ht⟩)

theorem prefix_in_factor (B : SignedGroupChart M A) (L : SignedGroupChart M C)
    (R : SignedGroupChart M D) (T : SignedGroupChart M E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (hn : M.mem n M.omega) (W : M.Map tags n M.two) (S : WordScan T.group w n p)
    (P : PrefixExterior M B.letters L.letters R.letters M.empty M.one tags p (M.succ i)) :
    (M.mem (M.app p (M.succ i)) L.group.carrier → M.app tags i = M.empty) ∧
    (M.mem (M.app p (M.succ i)) R.group.carrier → M.app tags i = M.one) := by
  obtain ⟨j,u,v,k,l,b,a,eq,tag,read,rfl,mark⟩ := P
  have jn := (pair_domain W tag).1
  have jw := M.omega_ord.1 _ hn _ jn
  have iw : M.mem i M.omega := M.omega_ord.1 _ (eq.symm ▸ M.laws.infinity.1.2 _ jw) _
    ((M.mem_succ _ _).mpr (.inr rfl))
  have e := M.succ_inj iw jw eq
  subst j
  rw [map_at S.map read,map_at W tag]
  rcases mark with ⟨z,c⟩|⟨o,c⟩
  · exact ⟨fun _ => z,fun h => (crossed_letter B L R overlap c h).elim⟩
  exact ⟨fun h => (crossed_letter B R L (fun x b a => overlap x a b) c h).elim,fun _ => o⟩

theorem long_alternation (B : SignedGroupChart M A) (L : SignedGroupChart M C)
    (R : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (IB : LiteralInclusion B.group T.group f)
    (IL : LiteralInclusion L.group T.group g) (IR : LiteralInclusion R.group T.group h)
    (hn : M.mem n M.omega) (long : M.mem M.one n)
    (I : AlternatingInput M B.group.carrier L.group.carrier R.group.carrier T.group.carrier f n w tags)
    (S : WordScan T.group w n p) :
    ¬(M.mem (M.app p n) L.group.carrier ∨ M.mem (M.app p n) R.group.carrier) := by
  obtain ⟨_,marks,_,_,_,_,read⟩ := build_marked_alternating_roster B L R T ab cb db
    IB.embed IB.read hn I
  have ext := alternating_prefix_exterior B L R T ab cb db overlap hn I S (marks := marks) read
  have nz := nonempty_set long
  obtain ⟨k,kw,rfl⟩ := (M.pred n hn).resolve_left nz
  have kn : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
  have pos : k ≠ M.empty := by
    intro eq
    subst k
    exact not_self M M.one long
  obtain ⟨i,iw,rfl⟩ := (M.pred k kw).resolve_left pos
  have last := prefix_in_factor B L R T overlap hn I.tags S
    (ext _ ((M.mem_succ _ _).mpr (.inr rfl)) nz)
  have prev := prefix_in_factor B L R T overlap hn I.tags S
    (ext _ ((M.mem_succ _ _).mpr (.inl kn)) pos)
  have ne := I.alternate _ kn
  have old := (S.map.2 _ ((M.mem_succ _ _).mpr (.inl kn))).1
  have eq : T.group.prod (M.app p (M.succ (M.succ i))) (T.group.inverse (M.app w (M.succ i))) =
      M.app p (M.succ i) := by
    rw [S.step _ kn]
    exact word_cancel_right T.group (I.words.2 _ kn).1 old
  rintro (l|r)
  · have z := last.1 l
    rcases I.colours _ kn with ⟨_,a⟩|⟨b,_⟩
    · exact ne ((prev.1 (eq ▸ IL.mul_mem l (IL.inv_mem a))).trans z.symm)
    exact M.succ_ne M.empty (b.symm.trans z)
  have o := last.2 r
  rcases I.colours _ kn with ⟨b,_⟩|⟨_,a⟩
  · exact M.succ_ne M.empty (o.symm.trans b)
  exact ne ((prev.2 (eq ▸ IR.mul_mem r (IR.inv_mem a))).trans o.symm)

theorem factor_tags {L R U : GroupCode M}
    (W : M.Map w n U.carrier)
    (cover : ∀ i, M.mem i n → M.mem (M.app w i) L.carrier ∨ M.mem (M.app w i) R.carrier) :
    ∃ tags, TaggedFactorWord M L.carrier R.carrier U.carrier n w tags := by
  obtain ⟨a,p⟩ := M.relate n M.two (push w (push L.carrier (push R.carrier (push M.empty (M.env M.one)))))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ ((s 1 = s 5 ∧ M.mem x (s 3)) ∨ (s 1 = s 6 ∧ M.mem x (s 4))))
    (by sets16410)
  change M.Rel n M.two a (fun i b => ∃ x, M.atPair w i x ∧
    ((b = M.empty ∧ M.mem x L.carrier) ∨ (b = M.one ∧ M.mem x R.carrier))) at p
  obtain ⟨tags,H,read⟩ := select p (fun i hi => by
    rcases cover i hi with h|h
    · exact ⟨M.empty,(M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))),
        _,(W.2 _ hi).2,.inl ⟨rfl,h⟩⟩
    exact ⟨M.one,(M.mem_succ _ _).mpr (.inr rfl),_,(W.2 _ hi).2,.inr ⟨rfl,h⟩⟩)
  refine ⟨tags,W,H,?_⟩
  intro i hi
  obtain ⟨_,hit,b⟩ := read _ hi
  rw [map_at W hit]
  exact b
end IU16410.DouchaMixed
