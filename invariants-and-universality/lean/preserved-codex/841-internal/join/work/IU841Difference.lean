import IU841Regular
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

theorem cashSub (h : d.ZF) (a b : Money h) (ab : a ≤ b) : ∃ c, a + c = b := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨C,hC⟩ := z.namedCuts
  let P (v : M) := ∃ t, IU842.plus d.z d.w a.val v t ∧ IU842.sub t b.val
  obtain ⟨L,hL⟩ := z.sep C P (by fm)
  have eq (c : Money h) : E c.val L ↔ a + c ≤ b := by
    constructor
    · intro e
      obtain ⟨t,p,tb⟩ := ((hL _).mp e).2
      rw [z.plusUnique p (Mass.sum a c)] at tb
      exact tb
    · exact fun le => (hL _).mpr ⟨(hC _).mpr c.ok,_,Mass.sum a c,le⟩
  obtain ⟨s,es⟩ := z.supMass L b (by
    intro t ht
    have ct := (hC _).mp ((hL t).mp ht).1
    let c : Money h := ⟨t,ct⟩
    exact ⟨ct,le_trans (le_add_of_nonneg_left (Mass.nn a)) ((eq c).mp ht)⟩)
  have ub (c : Money h) (t : a + c ≤ b) : c ≤ s :=
    fun x hx => (es x).mpr ⟨_,(eq _).mpr t,hx⟩
  have get {p : Frac h} (t : p.below s.val) : ∃ c, a+c ≤ b ∧ p.below c.val := by
    obtain ⟨r,rs,op⟩ := t
    obtain ⟨u,ul,ru⟩ := (es _).mp rs
    let c : Money h := ⟨u,(hC _).mp ((hL _).mp ul).1⟩
    exact ⟨c,(eq c).mp ul,r,ru,op⟩
  have le : a + s ≤ b := by
    apply z.compareCuts (a+s).ok b.ok
    intro p t
    rcases (((z.plus_iff_rational a.ok s.ok).mp (Mass.sum _ _)).2 p).mp t with
      pa|ps|⟨q,r,qa,rs,lt⟩
    · exact (Mass.read_lt _ _).mpr (lt_of_lt_of_le ((Mass.read_lt _ _).mp pa) ab)
    · obtain ⟨c,bc,pc⟩ := get ps
      exact (Mass.read_lt _ _).mpr (lt_of_lt_of_le ((Mass.read_lt _ _).mp pc)
        ((le_add_of_nonneg_left (Mass.nn a)).trans bc))
    · obtain ⟨c,bc,rc⟩ := get rs
      have u := (((z.plus_iff_rational a.ok c.ok).mp (Mass.sum _ _)).2 p).mpr
        (.inr (.inr ⟨q,r,qa,rc,lt⟩))
      exact (Mass.read_lt _ _).mpr (lt_of_lt_of_le ((Mass.read_lt _ _).mp u) bc)
  refine ⟨s,le_antisymm le ?_⟩
  by_contra no
  obtain ⟨p,pos,le'⟩ := Mass.gap (lt_of_not_ge no)
  rw [add_assoc] at le'
  have gt := Mass.realLt pos
  rw [Mass.realZero] at gt
  exact (lt_add_of_pos_right s gt).not_ge (ub _ le')

theorem leRefl (h : d.Inputs K) {x : M} (hx : d.num x) : le x x := by
  obtain ⟨a,ma,_⟩ := matchExists h hx
  exact (matchOrder h ma ma).mpr (subRefl _)

theorem numEq (h : d.Inputs K) {x y : M} (hx : d.num x) (hy : d.num y)
    (xy : le x y) (yx : le y x) : x = y := by
  obtain ⟨a,fa⟩ := realize h hx
  obtain ⟨b,fb⟩ := realize h hy
  have eq := le_antisymm ((valLe h fa fb).mp xy) ((valLe h fb fa).mp yx)
  subst b
  exact graphUnique h fa fb

theorem numZero (h : d.Inputs K) {x : M} (hx : d.num x) (e : le x d.O) : x = d.O := by
  obtain ⟨a,ma,_⟩ := matchExists h hx
  exact numEq h hx h.zero e ((matchOrder h (matchZero h) ma).mpr
    (fun _ t => ((h.zf.empty _).mp t).elim))

theorem plusZero (h : d.Inputs K) {x : M} (nx : d.num x) : d.plus d.O x x := by
  obtain ⟨a,fa⟩ := realize h nx
  obtain ⟨_,_,fz⟩ := (matchIff h).mp (matchZero h)
  exact (fitsSum h (hx := h.zero) (hy := nx) (hv := nx) fz fa fa).mpr (zero_add a)

theorem swapAdd (h : d.Inputs K) {x y v : M} (p : d.plus x y v) : d.plus y x v := by
  obtain ⟨a,fa⟩ := realize h p.1
  obtain ⟨b,fb⟩ := realize h p.2.1
  obtain ⟨c,fc⟩ := realize h p.2.2.1
  have e := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fa fb fc).mp p
  exact (fitsSum h (hx := p.2.1) (hy := p.1) (hv := p.2.2.1) fb fa fc).mpr
    ((add_comm b a).trans e)

theorem distExists (h : d.Inputs K) (a b : M) (ha : d.num a) (hb : d.num b) :
    ∃ v, d.dist a b v := by
  obtain ⟨x,fx⟩ := realize h ha
  obtain ⟨y,fy⟩ := realize h hb
  rcases le_total x y with t|t
  · obtain ⟨z,e⟩ := cashSub h.zf x y t
    obtain ⟨v,nv,fv⟩ := massToNum h z
    exact ⟨v,.inl ((fitsSum h (hx := ha) (hy := nv) (hv := hb) fx fv fy).mpr e)⟩
  · obtain ⟨z,e⟩ := cashSub h.zf y x t
    obtain ⟨v,nv,fv⟩ := massToNum h z
    exact ⟨v,.inr ((fitsSum h (hx := hb) (hy := nv) (hv := ha) fy fv fx).mpr e)⟩

theorem plusBelow (h : d.Inputs K) (p : d.plus x y v) : le y v := by
  obtain ⟨a,fa⟩ := realize h p.1
  obtain ⟨b,fb⟩ := realize h p.2.1
  obtain ⟨c,fc⟩ := realize h p.2.2.1
  have e := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fa fb fc).mp p
  exact (valLe h fb fc).mpr ((le_add_of_nonneg_left (Mass.nn a)).trans e.le)
end
end IU841.Link
