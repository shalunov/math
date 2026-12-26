import IU622Witness
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem tagged_sub {E C κ P D S : M.obj}
    (full : Restriction M E C κ C D) (rest : Restriction M E C κ P S) (hp : M.sub P C) :
    M.sub S D := by
  intro d hd
  obtain ⟨a,r,B,ha,hr,hB,h⟩ := (rest _).mp hd
  exact (full _).mpr ⟨a,r,B,ha,hp _ hr,hB,h⟩

variable {u : Mode}
namespace Data
variable (L : Data M u)

theorem restrictions (Z : ZF M) {P : M.obj} (hp : M.sub P L.C) :
    ∃ S, Restriction M L.E L.C L.κ P S ∧ M.sub S L.D := by
  let s := push L.E (push L.C (push L.κ (fun _ => P)))
  have d : IU622.D (M:=M) ⟨fun x => push x s⟩ (Tagged M L.E L.C L.κ P) :=
    V.tagged Z ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  obtain ⟨S,hS⟩ := separate Z s L.D _ d
  refine ⟨S,?_,fun _ h => ((hS _).mp h).1⟩
  intro x
  rw [hS]
  refine ⟨And.right,fun t => ⟨?_,t⟩⟩
  obtain ⟨a,r,B,ha,hr,hB,h⟩ := t
  exact (L.tagged _).mpr ⟨a,r,B,ha,hp _ hr,hB,h⟩

/-- A class meeting K is exactly a class represented by some point of K.
This includes *all* tags of a class that recurs in several rows. -/
theorem tagged_hit (Z : ZF M) {K S w : M.obj}
    (rest : Restriction M L.E L.C L.κ K S) (hk : M.sub K L.C) (hw : M.mem w L.D) :
    M.mem w S ↔ ∃ y, M.mem y K ∧ Hits M .tagged w y := by
  constructor
  · intro h
    obtain ⟨a,r,B,ha,hr,⟨e,he,hB⟩,rfl⟩ := (rest _).mp h
    have ee := (value Z L.relations he).2
    subst e
    exact ⟨r,hr,a,B,rfl,(hB r).mpr ⟨hk _ hr,(L.equivalences _ ha).1 _ (hk _ hr)⟩⟩
  · rintro ⟨y,hy,a,B,rfl,yB⟩
    obtain ⟨b,r,Q,hb,hr,⟨e,he,hQ⟩,p⟩ := (L.tagged _).mp hw
    obtain ⟨rfl,rfl⟩ := ord_inj Z p
    have ee := (value Z L.relations he).2
    subst e
    have h := L.equivalences _ hb
    have t := (hQ y).mp yB
    have v := h.2.1 _ _ hr t.1 t.2
    refine (rest _).mpr ⟨_,y,_,hb,hy,⟨_,he,?_⟩,rfl⟩
    intro z
    rw [hQ]
    exact and_congr_right fun hz => ⟨fun q => h.2.2 _ _ _ t.1 hr hz v q,
      fun q => h.2.2 _ _ _ hr t.1 hz t.2 q⟩

theorem realize_in (Z : ZF M) {P S n a t x m d : M.obj}
    (rest : Restriction M L.E L.C L.κ P S) (ha : M.Map a n L.κ) (hx : M.Map x m P)
    (hd : M.Map d n L.D) (r : Realizes M L.E L.C n a t x d) : M.Map d n S := by
  refine ⟨hd.1,?_⟩
  intro j hj
  obtain ⟨b,k,q,B,w,hb,_,hq,hB,eq,hw⟩ := r _ hj
  have h₁ := (ha.2 _ hj).1
  rw [← (value Z ha hb).2] at h₁
  have h₂ := (hx.2 _ (value Z hx hq).1).1
  rw [← (value Z hx hq).2] at h₂
  exact ⟨(rest _).mpr ⟨b,q,B,h₁,h₂,hB,(value Z hd hw).2.symm.trans eq⟩,(hd.2 _ hj).2⟩

/-- Characterization of the exact image at EVERY restriction P and point y.
No category, perfect-set, or avoidance assumption occurs in this equivalence. -/
theorem represented_iff (Z : ZF M) {P S y : M.obj}
    (rest : Restriction M L.E L.C L.κ P S) (hp : M.sub P L.C) (hy : M.mem y L.C) :
    (∃ i n d, M.mem i L.δ ∧ M.mem n M.omega ∧ M.Map d n S ∧
        Hits M u (M.app (M.app L.F i) d) y) ↔
    (∃ m x, M.mem m M.omega ∧ M.Map x m P ∧ M.InjOn x m ∧
        AnyBad M u L.E L.C L.D L.F L.δ L.κ m x y) := by
  constructor
  · rintro ⟨i,n,d,hi,hn,hd,hit⟩
    obtain ⟨m,a,t,x,hm,ha,ht,onto,hx,ox,r⟩ := finite_witnesses Z hn rest hd
    have full := enlarge hd (tagged_sub L.tagged rest hp)
    have hdom := (L.finite _).mpr ⟨n,hn,full⟩
    exact ⟨m,x,hm,hx,(inj_iff Z hx).mp ox,i,n,a,t,hm,hi,hn,ha,ht,onto,
      enlarge hx hp,hy,d,_,_,full,r,(L.family.2 _ hi).2,((L.functions _ hi).2 _ hdom).2,hit⟩
  · rintro ⟨m,x,_,hx,_,i,n,a,t,_,hi,hn,ha,_,_,_,_,d,f,w,hd,r,hf,hw,hit⟩
    have p := (value Z L.family hf).2
    subst f
    have q := (value Z (L.functions _ hi) hw).2
    subst w
    exact ⟨i,n,d,hi,hn,L.realize_in Z rest ha hx hd r,hit⟩

/-- A single graph records the exact bad output relation at every arity
and simultaneously computes every restriction, without choosing P or K. -/
theorem all_restrictions (Z : ZF M) :
    ∃ H, (∀ m x y, M.atPair H m (M.ordered x y) ↔ AnyBad M u L.E L.C L.D L.F L.δ L.κ m x y) ∧
      ∀ P, M.sub P L.C → ∃ S, Restriction M L.E L.C L.κ P S ∧
        ∀ y, M.mem y L.C →
          ((∃ i n d, M.mem i L.δ ∧ M.mem n M.omega ∧ M.Map d n S ∧
              Hits M u (M.app (M.app L.F i) d) y) ↔
           ∃ m x, M.mem m M.omega ∧ M.Map x m P ∧ M.InjOn x m ∧ M.atPair H m (M.ordered x y)) := by
  obtain ⟨_,_,_,_,H,_,_,_,_,_,hH,_⟩ := L.aggregate Z
  refine ⟨H,hH,?_⟩
  intro P hp
  obtain ⟨S,r,_⟩ := L.restrictions Z hp
  refine ⟨S,r,?_⟩
  intro y hy
  exact (L.represented_iff Z r hp hy).trans (exists_congr fun m => exists_congr fun x =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => (hH _ _ _).symm)

end Data

theorem full_tagged_family (Z : ZF M) (L : Data M .tagged) {P K S T : M.obj}
    (hp : M.sub P L.C) (hk : M.sub K L.C)
    (r : Restriction M L.E L.C L.κ P S) (q : Restriction M L.E L.C L.κ K T) :
    (∃ i n d, M.mem i L.δ ∧ M.mem n M.omega ∧ M.Map d n S ∧
      M.mem (M.app (M.app L.F i) d) T) ↔
    (∃ m x y, M.mem m M.omega ∧ M.Map x m P ∧ M.InjOn x m ∧ M.mem y K ∧
      AnyBad M .tagged L.E L.C L.D L.F L.δ L.κ m x y) := by
  have valid : ∀ i n d, M.mem i L.δ → M.mem n M.omega → M.Map d n S →
      M.mem (M.app (M.app L.F i) d) L.D := by
    intro i n d hi hn hd
    have hdom := (L.finite d).mpr ⟨n,hn,enlarge hd (tagged_sub L.tagged r hp)⟩
    exact L.outputs _ ((L.functions _ hi).2 _ hdom).1
  constructor
  · rintro ⟨i,n,d,hi,hn,hd,h⟩
    obtain ⟨y,hy,hit⟩ := (L.tagged_hit Z q hk (valid i n d hi hn hd)).mp h
    obtain ⟨m,x,hm,hx,ox,b⟩ := (L.represented_iff Z r hp (hk _ hy)).mp ⟨i,n,d,hi,hn,hd,hit⟩
    exact ⟨m,x,y,hm,hx,ox,hy,b⟩
  · rintro ⟨m,x,y,hm,hx,ox,hy,b⟩
    obtain ⟨i,n,d,hi,hn,hd,h⟩ := (L.represented_iff Z r hp (hk _ hy)).mpr ⟨m,x,hm,hx,ox,b⟩
    exact ⟨i,n,d,hi,hn,hd,(L.tagged_hit Z q hk (valid i n d hi hn hd)).mpr ⟨y,hy,h⟩⟩

end IU622
