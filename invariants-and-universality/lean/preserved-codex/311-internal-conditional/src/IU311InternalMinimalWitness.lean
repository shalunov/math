import IU311InternalCommonMark

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 9800

def PhysicalWitness (M : Model.{u}) (I ar L P : M.obj) (q : N M) (i x u w : M.obj) :=
  M.mem i I ∧ read M ar i = (lo q).v ∧
  ArrayOn M (patternDomain M q) x ∧ Injects M (patternDomain M q) x ∧
  (∀ k, M.mem k (patternDomain M q) → InPool M P (read M x k)) ∧
  Small M u ∧ M.sub u x ∧ M.mem w (Labels M (patternDomain M q) u (listAtPattern M ar L q i))

variable {Γ : Type u} {A : Ctx M Γ}

theorem dInPool {P x : Γ → M.obj} (hP : V A P) (hx : V A x) :
    D A (fun t => InPool M (P t) (x t)) := by
  unfold InPool
  apply D.exN
  apply D.ex
  let q := Num.norm (V.last A)
  let y := V.last A.up
  exact (y.mem (V.const _)).and (((hP.up.up.rd q.up.v).rd y).eq hx.up.up)

theorem vValues {x : Γ → M.obj} (hx : V A x) :
    V A (fun t => Values M (x t)) := by
  unfold Values Sets.atPair
  apply vCut (V.const _)
  apply D.ex
  exact (((V.last A.up).ord (V.last A).up).mem hx.up.up)

theorem dPhysicalWitness {I ar L P : M.obj} {q : Γ → N M} {i x u w : Γ → M.obj}
    (hq : Num A q) (hi : V A i) (hx : V A x) (hu : V A u) (hw : V A w) :
    D A (fun t => PhysicalWitness M I ar L P (q t) (i t) (x t) (u t) (w t)) := by
  unfold PhysicalWitness
  let d := vPatternDomain hq
  apply D.and (hi.mem (V.const _))
  apply D.and (((V.const ar).rd hi).eq hq.lo.v)
  apply D.and (dArray d hx)
  apply D.and
  · unfold Injects
    apply D.all
    apply D.all
    apply D.imp ((V.last A).up.mem d.up.up)
    apply D.imp ((V.last A.up).mem d.up.up)
    exact ((hx.up.up.rd (V.last A).up).eq (hx.up.up.rd (V.last A.up))).imp
      ((V.last A).up.eq (V.last A.up))
  apply D.and
  · apply D.all
    exact ((V.last A).mem d.up).imp (dInPool (V.const P) (hx.up.rd (V.last A)))
  exact (dSmall hu).and ((dSub hu hx).and (hw.mem (vLabels d hu (vListAtPattern hq hi))))

def witnessValueSets (M : Model.{u}) (I ar L P w : M.obj) :=
  cut M (M.power (Cantor M)) fun S =>
    ∃ (q : N M) (i x u : M.obj), PhysicalWitness M I ar L P q i x u w ∧ Values M u = S

theorem witnessValueSets_iff (I ar L P w S : M.obj) :
    M.mem S (witnessValueSets M I ar L P w) ↔
      ∃ (q : N M) (i x u : M.obj), PhysicalWitness M I ar L P q i x u w ∧ Values M u = S := by
  have d : D (base M) (fun S => ∃ (q : N M) (i x u : M.obj), PhysicalWitness M I ar L P q i x u w ∧ Values M u = S) := by
    apply D.exN
    apply D.ex
    apply D.ex
    apply D.ex
    exact (dPhysicalWitness (Num.norm (V.last (base M))).up.up.up
      (V.last (base M).up).up.up (V.last (base M).up.up).up (V.last (base M).up.up.up) (V.const w)).and
        ((vValues (V.last (base M).up.up.up)).eq (V.root M).up.up.up.up)
  refine (mem_cut _ d _).trans ⟨And.right,?_⟩
  intro p
  refine ⟨?_,p⟩
  obtain ⟨q,i,x,u,hw,rfl⟩ := p
  exact (M.power_spec _ _).mpr (values_small hw.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1).2

theorem actual_witness_for_occurrence {I ar L J len O P K i t w : M.obj}
    (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (hi : M.mem i I) (ht : Vector M (read M ar i) t) (it : Injects M (read M ar i) t)
    (occ : InList M ar L (build M (rawBank M P)) i t w) :
    ∃ (q : N M) (x u : M.obj), PhysicalWitness M I ar L P q i x u w ∧
      patternColumns M q = shapeRoster M (read M ar i) t ∧
      Enumerates M (patternDomain M q) (patternLayout M q) (read M ar i)
        (act M (build M (rawBank M P)) (read M ar i) t) x := by
  let n : N M := ⟨read M ar i,(fam.2.2.2 i hi).1⟩
  obtain ⟨q,eq,shape⟩ := pattern_real_shape (n:=n) (t:=t)
  have ni : read M ar i = (lo q).v := (congrArg N.v eq).symm
  have ht' : Vector M (lo q).v t := ni ▸ ht
  have shp : patternColumns M q = shapeRoster M (lo q).v t := by rw [eq]; exact shape
  obtain ⟨x,hx⟩ := mix.2.1 q t ht' shp (view M M.empty)
  have eq' := listAtPattern_matches (Ops:=L) ni x hx.1.1
  rw [raw_observed mix.1 ht' (ni ▸ it) hx.1] at eq'
  have pa := hx.2.2.1 i hi ni w
  rw [eq',← ni] at pa
  obtain ⟨u,small,sub,label⟩ := pa.mp occ
  have pool := array_point_in_pool mix.1 ht' hx.1 (fun i hi => (pattern_genuine q i hi).2)
  exact ⟨q,x,u,⟨hi,ni,hx.1.1,hx.1.2.1,pool,small,sub,label⟩,shape,ni.symm ▸ hx.1⟩

structure LeastPhysical (M : Model.{u}) (I ar L P w S : M.obj) : Prop where
  finite : Small M S
  own : M.mem S (witnessValueSets M I ar L P w)
  below : ∀ S', M.mem S' (witnessValueSets M I ar L P w) → M.sub S S'

theorem genuine_least_physical {I ar L J len O P K w : M.obj}
    (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (occ : Occurs M I ar L (build M (rawBank M P)) w) :
    ∃ S, LeastPhysical M I ar L P w S := by
  obtain ⟨i,hi,t,ht,it,found⟩ := occ
  obtain ⟨q,x,u,first,_,_⟩ := actual_witness_for_occurrence mix fam hi ht it found
  have bound (q : N M) (i x u) (v : PhysicalWitness M I ar L P q i x u w) : Small M (Values M u) :=
    (values_small v.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2.1).1
  have ef := (witnessValueSets_iff I ar L P w (Values M u)).mpr ⟨q,i,x,u,first,rfl⟩
  obtain ⟨s,sm,each⟩ := short (bound q i x u first) ef
  refine ⟨s,sm,each.1,fun t ht => ?_⟩
  have first' := each.1
  obtain ⟨p,j,y,v,h,rfl⟩ := (witnessValueSets_iff I ar L P w s).mp first'
  obtain ⟨o,k,z,r,g,rfl⟩ := (witnessValueSets_iff I ar L P w t).mp ht
  obtain ⟨v',r',sv,sr,subV,subR,eqV,_,wv,_⟩ := mark_on_overlap mix h.1 g.1 h.2.1 g.2.1
    h.2.2.1 h.2.2.2.1 g.2.2.1 g.2.2.2.1 h.2.2.2.2.1 g.2.2.2.2.1
    h.2.2.2.2.2.1 g.2.2.2.2.2.1 h.2.2.2.2.2.2.1 g.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 g.2.2.2.2.2.2.2
  have h' : PhysicalWitness M I ar L P p j y v' w :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,sv,fun _ k => h.2.2.2.2.2.2.1 _ (subV _ k),wv⟩
  have sub := each.2 _ ((witnessValueSets_iff I ar L P w (Values M v')).mpr ⟨p,j,y,v',h',rfl⟩)
    (fun z g => ((eqV z).mp g).1)
  exact fun z h => ((eqV z).mp (sub _ h)).2

theorem physical_least_restrict {I ar L J len O P K w S i x u : M.obj} {q : N M}
    (mix : OnMixedCopy M I ar L J len O P K) (least : LeastPhysical M I ar L P w S)
    (hw : PhysicalWitness M I ar L P q i x u w) :
    ∃ v, PhysicalWitness M I ar L P q i x v w ∧ M.sub v u ∧ Values M v = S := by
  obtain ⟨q',i',x',u',h,e⟩ := (witnessValueSets_iff I ar L P w S).mp least.own
  obtain ⟨v,_,sv,_,sub,_,eq,_,has,_⟩ := mark_on_overlap mix hw.1 h.1 hw.2.1 h.2.1
    hw.2.2.1 hw.2.2.2.1 h.2.2.1 h.2.2.2.1 hw.2.2.2.2.1 h.2.2.2.2.1
    hw.2.2.2.2.2.1 h.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2
  have wit : PhysicalWitness M I ar L P q i x v w :=
    ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,sv,fun _ k => hw.2.2.2.2.2.2.1 _ (sub _ k),has⟩
  have below := least.below _ ((witnessValueSets_iff I ar L P w (Values M v)).mpr ⟨q,i,x,v,wit,rfl⟩)
  refine ⟨v,wit,sub,M.ext _ _ (fun z => ⟨?_,below z⟩)⟩
  rw [← e]
  exact fun m => ((eq z).mp m).2

end IU311Internal

#print axioms IU311Internal.genuine_least_physical
#print axioms IU311Internal.physical_least_restrict
