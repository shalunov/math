import IU862NativeRawEnumeration

/-! A compact raw positive-prefix family compiles to the numerical
good-prefix interface locally along each degree array. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Preserve the old numerical word, not just the already-decoded raw
prefix. Only the next row's representative needs a new program code. -/
theorem encode_raw_extension {I p R r : M.obj} (baseR : RepresentsRows M I p R)
    {n w : N M} (sub : M.sub (S n).v I) (len : lo w = n)
    (rep : RepresentsRows M (S n).v (Restrict M (S n).v p) r)
    (same : Restrict M n.v r = DecodePrefix M R n w) :
    ∃ v : N M, Pre w v ∧ lo v = S n ∧ DecodePrefix M R (S n) v = r := by
  obtain ⟨j,hj⟩ := matching_row_code baseR sub rep (next n)
  let f := fun i : N M => if i < n then look w i else j
  have inf : Inside f := by
    apply graph_exists
    exact Num.cond ((Num.norm (V.root M)).lt (Num.const n))
      ((Num.const w).look (Num.norm (V.root M))) (Num.const j)
  let v := tab (S n) f
  refine ⟨v,⟨by rw [lo_tab,len]; exact .inr (next _) ,?_⟩,lo_tab _ _,?_⟩
  · intro i hi
    rw [len] at hi
    rw [look_tab inf (tll hi (.inr (next n)))]
    change look w i = (if i < n then look w i else j)
    rw [ite_eq_left hi]
  · apply M.ext
    intro z
    rw [decode_graph,rep.1.1]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    let k : N M := ⟨i,nat_sub_omega (S n) _ hi⟩
    have hk : k < S n := hi
    have go : Candidate M R k (look v k) = read M r k.v := by
      rw [look_tab inf hk]
      rcases ltS.mp hk with e|q
      · rw [e]
        change Candidate M R n (if n < n then look w n else j) = read M r n.v
        rw [ite_eq_right (ir _),hj]
      · change Candidate M R k (if k < n then look w k else j) = read M r k.v
        rw [ite_eq_left q,← decode_read R q,← same,at_read (restrict_graph n.v r) q]
    change (z = M.ordered k.v (Candidate M R (asN M k.v) (look v (asN M k.v)))) ↔
      z = M.ordered k.v (read M r k.v)
    rw [asN_v,go]

/-- Pos is the model's actual bank of raw prefixes with positive
remaining section. The measure interpretation is a separate input,
never replaced by a numerical tag or a choice of degree representative. -/
def GoodRaw (M : Model.{u}) (Pos : M.obj) (n : N M) (p r : M.obj) :=
  RepresentsRows M n.v p r ∧ M.mem r (read M Pos n.v)

def RawExtends (M : Model.{u}) (Pos : M.obj) (n : N M) (p : M.obj) :=
  ∀ s, GoodRaw M Pos n (Restrict M n.v p) s →
    ∃ t, GoodRaw M Pos (S n) p t ∧ Restrict M n.v t = s

def LocalCodeSet (M : Model.{u}) (Pos R : M.obj) (n : N M) :=
  collect M fun z => M.mem z (ProdObj M (Arrays M n.v) M.omega) ∧
    M.mem (DecodePrefix M R n (asN M (Second M z))) (read M Pos n.v)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dLocalCode (Pos R : M.obj) {n : Γ → N M} {z : Γ → M.obj}
    (dn : Num A n) (dz : V A z) :
    D A (fun t => M.mem (z t) (ProdObj M (Arrays M (n t).v) M.omega) ∧
      M.mem (DecodePrefix M R (n t) (asN M (Second M (z t)))) (read M Pos (n t).v)) :=
  (dz.mem (vProdObj (vArrays dn.v) (V.const _))).and
    ((vDecodePrefix R dn (Num.norm (vSecond dz))).mem ((V.const Pos).rd dn.v))

theorem localCode_spec (Pos R : M.obj) (n : N M) (z : M.obj) :
    M.mem z (LocalCodeSet M Pos R n) ↔ M.mem z (ProdObj M (Arrays M n.v) M.omega) ∧
      M.mem (DecodePrefix M R n (asN M (Second M z))) (read M Pos n.v) := by
  apply collect_spec
  obtain ⟨C,e⟩ := sep (ProdObj M (Arrays M n.v) M.omega)
    ((vDecodePrefix R (Num.const n) (Num.norm (vSecond (V.root M)))).mem
      (V.const (read M Pos n.v)))
  exact ⟨C,e⟩

theorem vLocalCode (Pos R : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => LocalCodeSet M Pos R (n t)) := by
  apply V.spec (r:=fun t b => ∀ z,
    M.mem z b ↔ M.mem z (ProdObj M (Arrays M (n t).v) M.omega) ∧
      M.mem (DecodePrefix M R (n t) (asN M (Second M z))) (read M Pos (n t).v))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (dLocalCode Pos R dn.up.up (V.last _))
  · exact fun t b => ⟨fun h => M.ext _ _ fun z => (h z).trans (localCode_spec Pos R _ _).symm,
      by rintro rfl; exact localCode_spec Pos R _⟩

def LocalCode (M : Model.{u}) (Pos R : M.obj) :=
  InternalGraph M M.omega (fun i => LocalCodeSet M Pos R (asN M i))

theorem localCode_read (Pos R : M.obj) (n : N M) :
    read M (LocalCode M Pos R) n.v = LocalCodeSet M Pos R n := by
  have g : GraphOn M M.omega (LocalCode M Pos R) (fun i => LocalCodeSet M Pos R (asN M i)) :=
    internal_graph_spec (vLocalCode Pos R (Num.norm (V.root M)))
  rw [at_read g n.ok,asN_v]

theorem good_word_iff_raw {Pos R I p : M.obj} (rep : RepresentsRows M I p R)
    {n w : N M} (sub : M.sub n.v I)
    (degreePrefix : M.mem (Restrict M n.v p) (Arrays M n.v)) :
    GoodWord M (LocalCode M Pos R) n (Restrict M n.v p) w ↔
      lo w = n ∧ GoodRaw M Pos n (Restrict M n.v p) (DecodePrefix M R n w) := by
  unfold GoodWord GoodRaw
  rw [localCode_read,localCode_spec,second_ord,asN_v,and_iff_right (pair_mem degreePrefix w.ok),
    and_iff_right (decode_has_representatives rep sub)]

theorem array_restrict_mem {I J p : M.obj} (h : M.sub I J) (hp : M.mem p (Arrays M J)) :
    M.mem (Restrict M I p) (Arrays M I) := by
  have e := prefixRestriction_map h
  have t := e.1.2 _ hp
  rwa [e.2 _ hp] at t

theorem extends_word_iff_raw {Pos R I x : M.obj} (rep : RepresentsRows M I x R)
    (hx : M.mem x (Arrays M I)) {n : N M} (sub : M.sub (S n).v I) :
    ExtendsGood M (LocalCode M Pos R) n (Restrict M (S n).v x) ↔
      RawExtends M Pos n (Restrict M (S n).v x) := by
  unfold ExtendsGood RawExtends
  have ss : M.sub n.v (S n).v := nat_sub_of_le (.inr (next n))
  have s := fun t h => sub t (ss t h)
  have e := restrict_restrict x ss
  rw [e]
  have old (w : N M) := good_word_iff_raw (Pos:=Pos) (w:=w) rep s (array_restrict_mem s hx)
  have fresh (w : N M) := good_word_iff_raw (Pos:=Pos) (w:=w) rep sub (array_restrict_mem sub hx)
  constructor
  · intro c r gr
    obtain ⟨w,l,t⟩ := encode_raw_prefix rep s gr.1
    have a := (old w).mpr ⟨l,t.symm ▸ gr⟩
    obtain ⟨v,b,d⟩ := c _ a
    have gn := (fresh v).mp d
    refine ⟨DecodePrefix M R (S n) v,gn.2,?_⟩
    rw [← t]
    apply M.ext
    intro q
    rw [restrict_graph,decode_graph]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    let j : N M := ⟨i,nat_sub_omega n _ hi⟩
    change (q = M.ordered j.v (read M (DecodePrefix M R (S n) v) j.v)) ↔
      q = M.ordered j.v (Candidate M R (asN M j.v) (look w (asN M j.v)))
    rw [asN_v,decode_read R (tll hi (.inr (next n)))]
    have hv := b.2 j (show j < lo w by rwa [l])
    rw [hv]
  · intro c w g
    have h := (old w).mp g
    obtain ⟨r,k,t⟩ := c _ h.2
    obtain ⟨v,a,b,e⟩ := encode_raw_extension rep sub h.1 k.1 t
    exact ⟨v,a,(fresh v).mpr ⟨b,e.symm ▸ k⟩⟩

def RawBranch (M : Model.{u}) (R G : M.obj) :=
  InternalGraph M M.omega (fun i => Candidate M R (asN M i) (val M G (asN M i)))

theorem raw_branch_represents {x R G : M.obj} (rep : RepresentsRows M M.omega x R) :
    RepresentsRows M M.omega x (RawBranch M R G) := by
  have h : GraphOn M M.omega (RawBranch M R G)
      (fun i => Candidate M R (asN M i) (val M G (asN M i))) :=
    internal_graph_spec (vCandidate R (Num.norm (V.root M))
      (Num.val (V.const G) (Num.norm (V.root M)))) 
  constructor
  · apply maps_of_graph h
    intro i hi
    let j : N M := ⟨i,hi⟩
    change M.mem (Candidate M R (asN M j.v) (val M G (asN M j.v))) (C M)
    rw [asN_v]
    exact (candidate_in_class rep (j:=val M G j) hi).1
  · intro i hi
    let j : N M := ⟨i,hi⟩
    rw [at_read h hi]
    change degree (view M (Candidate M R (asN M j.v) (val M G (asN M j.v)))) = read M x j.v
    rw [asN_v]
    exact (candidate_in_class rep (j:=val M G j) hi).2

theorem raw_branch_prefix {R G : M.obj} {n w : N M}
    (agree : ∀ j : N M, j < n → val M G j = look w j) :
    Restrict M n.v (RawBranch M R G) = DecodePrefix M R n w := by
  have h : GraphOn M M.omega (RawBranch M R G)
      (fun i => Candidate M R (asN M i) (val M G (asN M i))) :=
    internal_graph_spec (vCandidate R (Num.norm (V.root M))
      (Num.val (V.const G) (Num.norm (V.root M))))
  apply M.ext
  intro p
  rw [restrict_graph,decode_graph]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  let j : N M := ⟨i,nat_sub_omega n _ hi⟩
  rw [at_read h j.ok]
  change (p = M.ordered j.v (Candidate M R (asN M j.v) (val M G (asN M j.v)))) ↔
    p = M.ordered j.v (Candidate M R (asN M j.v) (look w (asN M j.v)))
  rw [asN_v,agree j hi]

/-- Cylinder-closedness in the real-row product. A genuinely closed
subset has this property because exact equality of a finite list
of real coordinates refines its finite-bit basic neighborhoods. -/
def RowClosed (M : Model.{u}) (K : M.obj) :=
  ∀ r, Maps M M.omega (C M) r →
    (∀ n : N M, ∃ t, M.mem t K ∧ Maps M M.omega (C M) t ∧
      Restrict M n.v t = Restrict M n.v r) → M.mem r K

def PrefixWitnessesIn (M : Model.{u}) (Pos K : M.obj) :=
  ∀ n : N M, ∀ r, M.mem r (read M Pos n.v) →
    ∃ t, M.mem t K ∧ Maps M M.omega (C M) t ∧ Restrict M n.v t = r

theorem decode_zero (R : M.obj) : DecodePrefix M R 0 0 = M.empty := by
  apply M.ext
  intro z
  rw [decode_graph]
  exact ⟨fun ⟨i,h,_⟩ => (M.empty_spec i h).elim,fun h => (M.empty_spec z h).elim⟩

/-- For any fixed degree array succeeding on the literal raw finite
tests, build actual raw representatives in the same closed set K.
No additional compact-readback axiom about the numerical code is used. -/
theorem raw_closed_witness (ad : AD M) {Pos K x : M.obj}
    (hx : M.mem x (Arrays M M.omega)) (root : M.mem M.empty (read M Pos (0 : N M).v))
    (closed : RowClosed M K) (actual : PrefixWitnessesIn M Pos K)
    (steps : ∀ n : N M, RawExtends M Pos n (Restrict M (S n).v x)) :
    ∃ r, RepresentsRows M M.omega x r ∧ M.mem r K := by
  obtain ⟨R,hR⟩ := representative_bank_of_ad ad (fun _ => id) ((arrays_spec _ _).mp hx)
  let H := LocalCode M Pos R
  have b0 : GoodWord M H 0 M.empty 0 := by
    have h := (good_word_iff_raw (Pos:=Pos) (n:=(0 : N M)) (w:=(0 : N M)) hR
      (nat_sub_omega _) (array_restrict_mem (nat_sub_omega _) hx))
    rw [restrict_zero] at h
    apply h.mpr
    refine ⟨lo_zero,?_,?_⟩
    · have e := decode_has_representatives (w:=(0 : N M)) hR (nat_sub_omega (0 : N M))
      rwa [restrict_zero] at e
    · rwa [decode_zero]
  have st (n : N M) : ExtendsGood M H n (Restrict M (S n).v x) :=
    (extends_word_iff_raw hR hx (nat_sub_omega (S n))).mpr (steps n)
  obtain ⟨G,hG⟩ := coded_branch_of_extension_tests H x b0 st
  let r := RawBranch M R G
  have hr : RepresentsRows M M.omega x r := raw_branch_represents hR
  refine ⟨r,hr,closed _ hr.1 ?_⟩
  intro n
  obtain ⟨w,g,e⟩ := hG.2 n
  have raw := (good_word_iff_raw hR (nat_sub_omega n)
    (array_restrict_mem (nat_sub_omega n) hx)).mp g
  obtain ⟨t,a,ht,q⟩ := actual n _ raw.2.2
  exact ⟨t,a,ht,q.trans (raw_branch_prefix e).symm⟩

end IU862.Native.Iteration.Raw
end
