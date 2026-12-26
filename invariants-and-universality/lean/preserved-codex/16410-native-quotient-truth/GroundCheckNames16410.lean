import CohenQuotientTruth16410
import Separation16410

/-! Faithfulness of ground check names in the actual Cohen quotient.
The chart is an internal recursion graph, not a supplied embedding.
Equality reflection uses internal Foundation on a definable finite
certificate trail; the ground need not be externally well-founded. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace IU16410.CohenRealization
open IU11121.Forcing

structure CheckChart (V : ZFCModel.{0}) where
  domain : V.obj
  range : V.obj
  graph : V.obj
  transitive : V.isTrans domain
  coded : V.Map graph domain range
  entries : ∀ a, V.mem a domain → ∀ x p,
    V.atPair (V.app graph a) x p ↔
      p = V.empty ∧ ∃ b, V.mem b a ∧ V.app graph b = x

private abbrev Below (V : ZFCModel.{0}) :=
  IU11121.Forcing.Refines (addOrder V)

variable {V : ZFCModel.{0}} {P : V.obj}

private def CertStep (V : ZFCModel.{0}) (P c p x y : V.obj) : Prop :=
  ∃ q, V.mem q P ∧ V.sub q p ∧
    (V.atPair c q (V.ordered x y) ∨ V.atPair c q (V.ordered y x))

private def Trail (V : ZFCModel.{0}) (P : V.obj) :
    List V.obj → V.obj → V.obj → V.obj → Prop
  | [], _, x, y => x = y
  | c :: cs, p, x, y => ∃ z, CertStep V P c p x z ∧ Trail V P cs p z y

private theorem step_flip {c p x y : V.obj} (h : CertStep V P c p x y) :
    CertStep V P c p y x := by
  obtain ⟨q,hq,l,h⟩ := h
  exact ⟨q,hq,l,h.symm⟩

private theorem trail_append {cs ds : List V.obj} {p x y z : V.obj}
    (h : Trail V P cs p x y) (g : Trail V P ds p y z) :
    Trail V P (cs ++ ds) p x z := by
  induction cs generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact g
  | cons c cs ih =>
    obtain ⟨u,hu,h'⟩ := h
    exact ⟨u,hu,ih h'⟩

private theorem trail_reverse {cs : List V.obj} {p x y : V.obj}
    (h : Trail V P cs p x y) : Trail V P cs.reverse p y x := by
  induction cs generalizing x with
  | nil =>
    change x = y at h
    exact h.symm
  | cons c cs ih =>
    obtain ⟨u,hu,h'⟩ := h
    rw [List.reverse_cons]
    exact trail_append (ih h') (show Trail V P [c] p u x from ⟨x,step_flip hu,rfl⟩)

private theorem trail_mono {cs : List V.obj} {p q x y : V.obj}
    (h : Trail V P cs p x y) (l : Below V q p) : Trail V P cs q x y := by
  induction cs generalizing x with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨u,⟨r,hr,l',c'⟩,tail⟩ := h
    exact ⟨u,⟨r,hr,fun z hz => l.2.2 z (l' z hz),c'⟩,ih tail⟩

private theorem step_children (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {c p x y : V.obj} (hp : V.AddCondition p)
    (good : Certificate (addOrder V) c) (h : CertStep V P c p x y) :
    Forward (addOrder V) (CertStep V P c) p x y := by
  intro q a l ha
  obtain ⟨v,hv,pv,left|right⟩ := h
  · have p_v : Below V p v := ⟨hp,(hP _).mp hv,pv⟩
    have tr : Triples (addOrder V) c v x y := ⟨p_v.2.1,left⟩
    obtain ⟨r,b,rl,eb,t⟩ := (good v x y tr).1 _ _ (l.trans p_v) ha
    exact ⟨r,b,rl,eb,⟨r,(hP _).mpr rl.1,fun _ hz => hz,.inl t.2⟩⟩
  · have p_v : Below V p v := ⟨hp,(hP _).mp hv,pv⟩
    have tr : Triples (addOrder V) c v y x := ⟨p_v.2.1,right⟩
    obtain ⟨r,b,rl,eb,t⟩ := (good v y x tr).2 _ _ (l.trans p_v) ha
    exact ⟨r,b,rl,eb,⟨r,(hP _).mpr rl.1,fun _ hz => hz,.inl t.2⟩⟩

private theorem trail_children (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {cs : List V.obj} {p x y : V.obj} (hp : V.AddCondition p)
    (good : ∀ c ∈ cs, Certificate (addOrder V) c)
    (h : Trail V P cs p x y) :
    Forward (addOrder V) (Trail V P cs) p x y := by
  induction cs generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact fun q a l e => ⟨q,a,self l.1,e,rfl⟩
  | cons c cs ih =>
    intro q a l e
    obtain ⟨u,left,right⟩ := h
    obtain ⟨r,b,rl,eb,ab⟩ := step_children hP hp (good _ (by simp)) left _ _ l e
    obtain ⟨s,d,sl,ed,bd⟩ := ih (fun v hv => good _ (by simp [hv])) right _ _ (rl.trans l) eb
    have ab' : CertStep V P c s a b := by
      obtain ⟨v,hv,vl,k⟩ := ab
      exact ⟨v,hv,fun i hi => sl.2.2 i (vl i hi),k⟩
    exact ⟨s,d,sl.trans rl,ed,⟨b,ab',bd⟩⟩

private theorem matches_trail (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {p x y : V.obj} (h : Matches (addOrder V) p x y) :
    ∃ cs : List V.obj, (∀ c ∈ cs, Certificate (addOrder V) c) ∧ Trail V P cs p x y := by
  induction h with
  | same => exact ⟨[],by simp,rfl⟩
  | @coded c p q x y l hc e =>
    exact ⟨[c],by simpa using hc,⟨y,⟨q,(hP _).mpr l.2.1,l.2.2,.inl e.2⟩,rfl⟩⟩
  | flip _ ih =>
    obtain ⟨cs,g,t⟩ := ih
    exact ⟨cs.reverse,fun c hc => g c (by simpa using hc),trail_reverse t⟩
  | chain _ _ ih jh =>
    obtain ⟨cs,g,t⟩ := ih
    obtain ⟨ds,k,u⟩ := jh
    exact ⟨cs ++ ds,fun c hc => (List.mem_append.mp hc).elim (g c) (k c),trail_append t u⟩

open ZFCModel

private theorem dPairPair (V : ZFCModel.{0}) (c p x y : Nat) :
    V.D (fun s => V.atPair (s c) (s p) (V.ordered (s x) (s y))) := by
  have d : V.D (fun s => ∃ u, u = V.ordered (s x) (s y) ∧ V.atPair (s c) (s p) u) := by
    apply D.some
    exact (D.orderedEq V 0 (x+1) (y+1)).both (D.atPair V (c+1) (p+1) 0)
  exact d.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h, fun h => ⟨_,rfl,h⟩⟩

private theorem dCertStep (V : ZFCModel.{0}) (P c p x y : Nat) :
    V.D (fun s => CertStep V (s P) (s c) (s p) (s x) (s y)) := by
  unfold CertStep
  apply D.some
  exact (D.atom V 0 (P+1)).both ((D.sub V 0 (p+1)).both
    ((dPairPair V (c+1) 0 (x+1) (y+1)).either (dPairPair V (c+1) 0 (y+1) (x+1))))

private theorem dTrail (V : ZFCModel.{0}) (is : List Nat) (shift : Nat → Nat) (P p x y : Nat) :
    V.D (fun s => Trail V (s P) (is.map fun i => s (shift i)) (s p) (s x) (s y)) := by
  induction is generalizing shift P p x y with
  | nil => exact D.equal V x y
  | cons c cs ih =>
    change V.D (fun s => ∃ z, CertStep V (s P) (s (shift c)) (s p) (s x) z ∧
      Trail V (s P) (cs.map fun i => s (shift i)) (s p) z (s y))
    apply D.some
    exact (dCertStep V (P+1) (shift c+1) (p+1) (x+1) 0).both
      (ih (fun i => shift i + 1) (P+1) (p+1) 0 (y+1))

private def Bad (V : ZFCModel.{0}) (A f P : V.obj) (cs : List V.obj) (x : V.obj) : Prop :=
  ∃ y p u v, V.mem y A ∧ x ≠ y ∧ V.mem p P ∧
    V.atPair f x u ∧ V.atPair f y v ∧ Trail V P cs p u v

private theorem dBad (V : ZFCModel.{0}) (is : List Nat) (shift : Nat → Nat)
    (A f P x : Nat) :
    V.D (fun s => Bad V (s A) (s f) (s P) (is.map fun i => s (shift i)) (s x)) := by
  unfold Bad
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.atom V 3 (A+4)).both ((D.equal V (x+4) 3).neg.both
    ((D.atom V 2 (P+4)).both ((D.atPair V (f+4) (x+4) 1).both
      ((D.atPair V (f+4) 3 0).both (dTrail V is (fun i => shift i + 4) (P+4) 2 1 0)))))

private theorem list_parameters {U : Type} (d : U) (cs : List U) :
    ∃ (is : List Nat) (env : Nat → U), is.map env = cs := by
  induction cs with
  | nil => exact ⟨[],fun _ => d,rfl⟩
  | cons c cs ih =>
    obtain ⟨is,env,eq⟩ := ih
    exact ⟨0 :: is.map Nat.succ,push c env,by simpa [List.map_map, Function.comp_def, push] using eq⟩

private theorem bad_set (C : CheckChart V) (P : V.obj) (cs : List V.obj) :
    ∃ S, ∀ x, V.mem x S ↔ V.mem x C.domain ∧ Bad V C.domain C.graph P cs x := by
  obtain ⟨is,env,he⟩ := list_parameters V.empty cs
  let par := push C.domain (push C.graph (push P env))
  obtain ⟨S,hS⟩ := V.cut C.domain par _ (dBad V is (fun i => i+4) 1 2 3 0)
  refine ⟨S,fun x => ?_⟩
  simpa only [par, push, he] using hS x

private theorem top_entry (C : CheckChart V) {p a b : V.obj} (hp : V.AddCondition p)
    (ha : V.mem a C.domain) (hb : V.mem b a) :
    Entry (addOrder V) p (V.app C.graph b) (V.app C.graph a) :=
  ⟨V.empty,⟨hp,empty_condition V,fun x h => (V.laws.empty_spec x h).elim⟩,
    (C.entries _ ha _ _).mpr ⟨rfl,b,hb,rfl⟩⟩

private theorem path_reflects (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    (C : CheckChart V) {cs : List V.obj} (good : ∀ c ∈ cs, Certificate (addOrder V) c)
    {p a b : V.obj} (hp : V.AddCondition p) (ha : V.mem a C.domain) (hb : V.mem b C.domain)
    (h : Trail V P cs p (V.app C.graph a) (V.app C.graph b)) : a = b := by
  by_contra hab
  obtain ⟨B,hB⟩ := bad_set C P cs
  have haB : V.mem a B := (hB a).mpr ⟨ha,b,p,_,_,hb,hab,(hP _).mpr hp,
    (C.coded.2 _ ha).2,(C.coded.2 _ hb).2,h⟩
  obtain ⟨x,hx,min⟩ := V.laws.foundation B (fun e => V.laws.empty_spec _ (e ▸ haB))
  obtain ⟨hxA,y,q,u,v,hyA,hxy,hq,hxu,hyv,huv⟩ := (hB x).mp hx
  have eu := map_at C.coded hxu
  have ev := map_at C.coded hyv
  subst u v
  have hq' := (hP _).mp hq
  have reflect {i j r : V.obj} (hi : V.mem i x) (hj : V.mem j y) (hr : V.AddCondition r)
      (tr : Trail V P cs r (V.app C.graph i) (V.app C.graph j)) : i = j := by
    by_contra hij
    have iA := C.transitive x hxA i hi
    have jA := C.transitive y hyA j hj
    exact min i hi ((hB i).mpr ⟨iA,j,r,_,_,jA,hij,(hP _).mpr hr,
      (C.coded.2 _ iA).2,(C.coded.2 _ jA).2,tr⟩)
  apply hxy
  apply V.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨r,v,rl,⟨t,rt,e⟩,tr⟩ := trail_children hP hq' good huv _ _ (self hq') (top_entry C hq' hxA hz)
    obtain ⟨_,w,hw,we⟩ := (C.entries _ hyA _ _).mp e
    subst v
    exact (reflect hz hw rl.1 tr).symm ▸ hw
  · intro hz
    have gRev : ∀ c ∈ cs.reverse, Certificate (addOrder V) c := fun c hc => good c (by simpa using hc)
    obtain ⟨r,u,rl,⟨t,rt,e⟩,tr⟩ := trail_children hP hq' gRev (trail_reverse huv) _ _
      (self hq') (top_entry C hq' hyA hz)
    obtain ⟨_,w,hw,we⟩ := (C.entries _ hxA _ _).mp e
    subst u
    have rev : Trail V P cs r (V.app C.graph w) (V.app C.graph z) := by
      simpa using trail_reverse tr
    exact (reflect hw hz rl.1 rev) ▸ hw

/-- Equality of check names reflects ground equality, using only the
ground's internal membership axioms and the actual coded condition set. -/
theorem check_names_reflect (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (C : CheckChart V)
    {p a b : V.obj} (hp : V.AddCondition p) (ha : V.mem a C.domain) (hb : V.mem b C.domain)
    (h : Matches (addOrder V) p (V.app C.graph a) (V.app C.graph b)) : a = b := by
  obtain ⟨cs,good,trail⟩ := matches_trail hP h
  exact path_reflects hP C good hp ha hb trail

/-- Exact ground check names in the specified actual generic quotient. -/
def checkEmbed (C : CheckChart V) {F : GenericFilter V} (g : GenericOnAdd F) :
    {x // V.mem x C.domain} → g.Domain := fun x => g.name (V.app C.graph x.val)

theorem checkEmbed_injective (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (C : CheckChart V)
    {F : GenericFilter V} (g : GenericOnAdd F) : Function.Injective (checkEmbed C g) := by
  intro a b e
  obtain ⟨p,hp,m⟩ := g.name_eq.mp e
  exact Subtype.ext (check_names_reflect hP C (F.condition _ hp) a.property b.property m)

/-- Every member of a ground check name in the quotient is a check name
of an actual earlier ground member, not only members already in range. -/
theorem checkEmbed_members (C : CheckChart V) {F : GenericFilter V}
    (g : GenericOnAdd F) (b : {x // V.mem x C.domain}) (z : g.Domain) :
    g.mem z (checkEmbed C g b) ↔
      ∃ a : {x // V.mem x C.domain}, V.mem a.val b.val ∧ checkEmbed C g a = z := by
  have top : F.holds V.empty := by
    obtain ⟨p,hp⟩ := F.nonempty
    exact F.weaker _ _ hp (empty_condition V) (fun x h => (V.laws.empty_spec x h).elim)
  rw [checkEmbed,cohen_name_members F g]
  constructor
  · rintro ⟨u,p,_,ent,e⟩
    obtain ⟨_,a,ha,rfl⟩ := (C.entries _ b.property _ _).mp ent
    exact ⟨⟨a,C.transitive _ b.property _ ha⟩,ha,e⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨_,V.empty,top,(C.entries _ b.property _ _).mpr ⟨rfl,_,ha,rfl⟩,e⟩

theorem checkEmbed_mem_iff (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (C : CheckChart V)
    {F : GenericFilter V} (g : GenericOnAdd F) (a b : {x // V.mem x C.domain}) :
    g.mem (checkEmbed C g a) (checkEmbed C g b) ↔ V.mem a.val b.val := by
  rw [checkEmbed_members C g]
  exact ⟨fun ⟨w,hw,eq⟩ => (checkEmbed_injective hP C g eq) ▸ hw, fun h => ⟨a,h,rfl⟩⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.check_names_reflect
#print axioms IU16410.CohenRealization.checkEmbed_injective
#print axioms IU16410.CohenRealization.checkEmbed_members
#print axioms IU16410.CohenRealization.checkEmbed_mem_iff
