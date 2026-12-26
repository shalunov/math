import IU822FairDefs
import IU822FairBounds

/-! The lower rational cuts representing fair-coin values are obtained by
internal separation. The common-denominator sum uses an explicit zero
alternative for a summand whose cut has no members. -/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb Budget
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

theorem coinValue.unique (h : M ⊨ zf) {X v w : M} (hv : coinValue X v) (hw : coinValue X w) :
    v = w := zf_extensionality h v w (fun p => (hv p).trans (hw p).symm)

theorem coin_exists (h : M ⊨ zf) (X : M) : ∃! v, coinValue X v := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨P,hP⟩ := zf_productBound h W W
  have hd : (Set.univ : Set M).Definable₁ L
      {p | ∃ a b, orderedPair p a b ∧ fraction a b ∧ strict X a b} :=
    parameters (M := M) (n := 1) (k := 1)
      (dex (dex (dand
        (dorderedPair (α := ((Fin 1 ⊕ Fin 1) ⊕ Unit) ⊕ Unit)
          (.inl (.inl (.inr 0))) (.inl (.inr ())) (.inr ()))
        (dand (dfraction (α := ((Fin 1 ⊕ Fin 1) ⊕ Unit) ⊕ Unit)
          (.inl (.inr ())) (.inr ()))
          (dstrict (α := ((Fin 1 ⊕ Fin 1) ⊕ Unit) ⊕ Unit)
            (.inl (.inl (.inl 0))) (.inl (.inr ())) (.inr ())))))) ![X]
  obtain ⟨v,hv⟩ := zf_separation h P hd
  have hc : coinValue X v := by
    intro p
    refine (hv p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩
    obtain ⟨a,b,hab,hf,_⟩ := hp
    exact hP p a b ((hW.mem_iff _).mpr hf.1) ((hW.mem_iff _).mpr hf.2.1) hab
  exact ⟨v,hc,fun _ hw => coinValue.unique h hw hc⟩

theorem coinValue.typed {X v a b : M} (hv : coinValue X v) (ha : app v a b) :
    fraction a b ∧ strict X a b := by
  obtain ⟨p,hp,hm⟩ := ha
  obtain ⟨x,y,hxy,hf,hx⟩ := (hv p).mp hm
  obtain ⟨rfl,rfl⟩ := orderedPair_inj hp hxy
  exact ⟨hf,hx⟩

variable {h : M ⊨ zf}

theorem coinValue.read {X v : M} (hv : coinValue X v) (t : Q h) :
    app v t.a.val t.b.val ↔ below X t := by
  refine ⟨fun ha => (hv.typed ha).2,?_⟩
  intro ht
  obtain ⟨p,hp⟩ := zf_orderedPair h t.a.val t.b.val
  exact ⟨p,hp,(hv p).mpr ⟨_,_,hp,t.frac,ht⟩⟩

/-- Equal-valued representatives of the zero summand need not have
denominator one. Only the numerator is constrained to be zero. -/
private theorem zero_num (t : Q h) : zero t.a.val ↔ t ≤ 0 := by
  rw [← Q.not_lt,Q.pos_iff]
  exact ⟨fun hz hp => Num.nz hp hz,fun hn => Classical.byContradiction
    (fun hz => hn (Num.pos hz))⟩

private theorem recover {X v : M} (hv : coinValue X v) (t : Q h)
    (ht : zero t.a.val ∨ app v t.a.val t.b.val) :
    ∃ u : Q h, (u = 0 ∨ below X u) ∧ t ≤ u := by
  rcases ht with hz | ha
  · exact ⟨0,.inl rfl,(zero_num t).mp hz⟩
  · exact ⟨t,.inr ((hv.read t).mp ha),le_rfl⟩

private theorem applySummand {X v : M} (hv : coinValue X v) {a t : Q h}
    (ha : a = 0 ∨ below X a) (ht : t ≤ a) :
    zero t.a.val ∨ app v t.a.val t.b.val := by
  rcases ha with rfl | hbelow
  · exact .inl ((zero_num t).mpr ht)
  · exact .inr ((hv.read t).mpr (hbelow.down ht))

theorem coinValue.unit (h : M ⊨ zf) {X v : M} (hv : coinValue X v)
    (hx : cantorSubset X) : unitCut v := by
  constructor
  · intro p hp
    obtain ⟨a,b,hab,hf,hs⟩ := (hv p).mp hp
    let t := ratOf h hf
    have hb : below X t := hs
    have ht : t < 1 := Q.not_le.mp (fun hle => hb.not_cover ((cover_one h hx).increase hle))
    have hlt : t.a * 1 < 1 * t.b := ht
    rw [mul_one,one_mul] at hlt
    exact ⟨a,b,hab,hf,hlt⟩
  · intro a b hf
    let t := ratOf h hf
    refine (hv.read t).trans ⟨?_,?_⟩
    · intro ht
      obtain ⟨y,hy,hcy⟩ := below_iff.mp ht
      obtain ⟨e,he,hgap⟩ := Q.gap hy
      have hte : t < t + e := by
        simpa only [add_zero] using (Q.add_lt_add_iff_left t).mpr he
      have hte' : t + e < y := by
        have hinc : t + e < t + e + e := by
          simpa only [add_zero] using (Q.add_lt_add_iff_left (t + e)).mpr he
        exact lt_trans hinc hgap
      have hb : below X (t + e) := below_iff.mpr ⟨y,hte',hcy⟩
      exact ⟨_,_,(t+e).frac,(hv.read _).mpr hb,(t.ratio_iff (t+e)).mpr hte⟩
    · rintro ⟨c,d,hg,ha,hlt⟩
      let u := ratOf h hg
      exact ((hv.read u).mp ha).down ((t.ratio_iff u).mp hlt).le

theorem coinValue.rat {X v : M} (hv : coinValue X v) (hx : cantorSubset X)
    (q : Q h) (hc : ∀ t : Q h, below X t ↔ t < q) :
    rationalValue v q.a.val q.b.val := by
  refine ⟨hv.unit h hx,q.frac,?_⟩
  intro a b hf
  let t := ratOf h hf
  exact (hv.read t).trans ((hc t).trans (t.ratio_iff q).symm)

/-- Transfer addition of strict lower approximations to the membership
formula with one common positive denominator. -/
theorem coinValue.sum (h : M ⊨ zf) {X Y U v w z : M}
    (hv : coinValue X v) (hw : coinValue Y w) (hz : coinValue U z)
    (_hx : cantorSubset X) (_hy : cantorSubset Y) (_hu : cantorSubset U)
    (hc : ∀ t : Q h, below U t ↔ ∃ a b : Q h,
      (a = 0 ∨ below X a) ∧ (b = 0 ∨ below Y b) ∧ t < a + b) :
    sumCut v w z := by
  intro x y hf
  let t := ratOf h hf
  refine (hz.read t).trans ((hc t).trans ⟨?_,?_⟩)
  · rintro ⟨a,b,ha,hb,hlt⟩
    obtain ⟨m,n,d,hd,hm,hn⟩ := Q.common a b
    let r : Q h := ⟨m,d,hd⟩
    let s : Q h := ⟨n,d,hd⟩
    let g : Q h := ⟨m+n,d,hd⟩
    have hle : a + b ≤ g := (Q.add_le_add hm.1 hn.1).trans (Q.add_same m n hd).1
    exact ⟨m.val,n.val,d.val,(m+n).val,r.frac,s.frac,
      applySummand hv ha hm.2,applySummand hw hb hn.2,Num.adds m n,
      (t.ratio_iff g).mpr (lt_of_lt_of_le hlt hle)⟩
  · rintro ⟨a,b,e,s,ha,hb,hv',hw',hs,hlt⟩
    let r := ratOf h ha
    let u := ratOf h hb
    let g : Q h := ⟨r.a+u.a,r.b,r.pos⟩
    obtain ⟨p,hp,hrp⟩ := recover hv r hv'
    obtain ⟨q,hq,huq⟩ := recover hw u hw'
    have hle : g ≤ p + q :=
      (Q.add_same r.a u.a r.pos).2.trans (Q.add_le_add hrp huq)
    rw [zf_add_unique h hs (Num.adds r.a u.a)] at hlt
    exact ⟨p,q,hp,hq,lt_of_lt_of_le ((t.ratio_iff g).mp hlt) hle⟩

end
end IU822Internal.Fair
