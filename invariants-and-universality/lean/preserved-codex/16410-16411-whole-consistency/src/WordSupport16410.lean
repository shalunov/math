import RelabelWords16410

/-! Literal support of words is preserved by internal generator maps.
Internally directed unions commute with the signed carrier. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A B C D E f h x : M.obj}

theorem chart_inc (T : SignedGroupChart M A) (S : SignedGroupChart M B) (sub : M.sub A B) :
    M.sub T.group.carrier S.group.carrier ∧
      ∀ a b, M.mem a T.group.carrier → M.mem b T.group.carrier → T.group.prod a b = S.group.prod a b := by
  obtain ⟨_,m,r⟩ := signed_chart_inclusion T S sub
  have I := LiteralInclusion.mk m r
  exact ⟨I.sub,fun _ _ hx hy => I.mul hx hy⟩

theorem letter_over {i t : M.obj} (T : SignedGroupChart M A) (hx : M.mem x T.group.carrier)
    (P : LetterWord M i t x) (hi : M.mem i B) : Over M B x := by
  obtain ⟨l,_,rfl,rfl,lp⟩ := P
  have L := (code_read.mp ((T.word_iff _).mp hx)).2.1
  intro n w j a z s eq hit letter
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  have hj := (pair_domain L hit).1
  have e := ((M.mem_succ _ _).mp hj).resolve_left (M.laws.empty_spec j)
  subst j
  exact (ordered_inj ((map_at L lp).symm.trans ((map_at L hit).trans letter))).1 ▸ hi

theorem Renames.over {T : SignedGroupChart M A} {V : SignedGroupChart M B}
    (P : Renames T V f h) (ca : M.sub C A) (db : M.sub D B)
    (maps : ∀ i, M.mem i C → M.mem (M.app f i) D)
    (hx : M.mem x T.group.carrier) (ov : Over M C x) : Over M D (M.app h x) := by
  obtain ⟨S⟩ := signed_chart_exists C
  obtain ⟨U⟩ := signed_chart_exists D
  obtain ⟨incl,mul⟩ := chart_inc S T ca
  obtain ⟨incl',mul'⟩ := chart_inc U V db
  obtain ⟨X,r⟩ := M.cut S.group.carrier (push h (M.env U.group.carrier))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.mem y (s 2)) (by sets16410)
  change ∀ w, M.mem w X ↔ M.mem w S.group.carrier ∧ ∃ y, M.atPair h w y ∧ M.mem y U.group.carrier at r
  have read (w) (hw : M.mem w S.group.carrier) : M.mem w X ↔ M.mem (M.app h w) U.group.carrier := by
    rw [r]
    constructor
    · rintro ⟨_,_,a,b⟩
      rw [map_at P.2.1.1 a]
      exact b
    exact fun hit => ⟨hw,_,(P.2.1.1.2 _ (incl _ hw)).2,hit⟩
  have all : M.sub S.group.carrier X := by
    refine signed_closure S ((read _ S.group.unit_mem).mpr ?_) ?_
    · rw [S.identity,← T.identity,P.2.1.2.1,V.identity,← U.identity]
      exact U.group.unit_mem
    intro w a l hw ih ha L tip
    obtain ⟨i,t,hi,ht,rfl⟩ := (S.signed.letters _).mp ha
    have s := letter_code S L
    have t0 := incl _ s
    have hit := P.2.2 _ _ _ (ca _ hi) ht t0 ⟨_,_,rfl,rfl,tip⟩
    have h' := (P.2.1.1.2 _ t0).1
    have letter := (over_iff V U db h').mp (letter_over V h' hit (maps _ hi))
    have u := (read _ hw).mp ih
    apply (read _ (product_mem S.group hw s)).mpr
    rw [mul _ _ hw s,P.2.1.2.2 _ _ (incl _ hw) t0,← mul' _ _ u letter]
    exact product_mem U.group u letter
  have sub := (over_iff T S ca hx).mp ov
  exact (over_iff V U db (P.2.1.1.2 _ hx).1).mpr ((read _ sub).mp (all _ sub))

theorem support_mono (sub : M.sub A B) (p : Over M A x) : Over M B x :=
  fun _ _ _ _ _ _ e j k => sub _ (p _ _ _ _ _ _ e j k)

theorem directed_support (T : SignedGroupChart M A) (hx : M.mem x T.group.carrier)
    (nonempty : ∃ c, M.mem c D)
    (dir : ∀ b c, M.mem b D → M.mem c D → ∃ u, M.mem u D ∧ M.sub b u ∧ M.sub c u)
    (ov : Over M (M.sUnion D) x) : ∃ c, M.mem c D ∧ Over M c x := by
  obtain ⟨n,l,rfl,hn,L,_⟩ := (T.word_iff _).mp hx
  let partialAt (i c : M.obj) := ∀ j a z s, M.mem j i → M.atPair l j a → a = M.ordered z s → M.mem z c
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) → ∃ c, M.mem c D ∧ partialAt i c := by
    refine M.induct (push (M.succ n) (push D (M.env l)))
      (fun e => M.mem (e 0) (e 1) → ∃ c, M.mem c (e 2) ∧
        ∀ j a z s, M.mem j (e 0) → M.atPair (e 3) j a → a = M.ordered z s → M.mem z c)
      (by sets16410) ?_ ?_
    · obtain ⟨c,hc⟩ := nonempty
      exact fun _ => ⟨c,hc,fun _ _ _ _ h => (M.laws.empty_spec _ h).elim⟩
    intro i _ ih hi
    have k := insertion_predecessor_row hn hi
    obtain ⟨b,hb,p⟩ := ih ((M.mem_succ _ _).mpr (.inl k))
    have h := L.2 _ k
    obtain ⟨z,s,_,_,eq⟩ := (T.signed.letters _).mp h.1
    obtain ⟨c,hc,zc⟩ := (M.laws.union_spec _ _).mp (ov _ _ _ _ _ _ rfl h.2 eq)
    obtain ⟨u,hu,bu,cu⟩ := dir _ _ hb hc
    refine ⟨u,hu,?_⟩
    intro j a z' t hj hit e
    rcases (M.mem_succ _ _).mp hj with old|rfl
    · exact bu _ (p _ _ _ _ old hit e)
    change M.atPair l _ a at hit
    have same := (ordered_inj (eq.symm.trans ((map_at L hit).trans e))).1
    exact same ▸ cu _ zc
  obtain ⟨c,hc,p⟩ := all n hn ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨c,hc,?_⟩
  intro m w j a z s eq hit e
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact p _ _ _ _ (pair_domain L hit).1 hit e
end IU16410.DouchaMixed
