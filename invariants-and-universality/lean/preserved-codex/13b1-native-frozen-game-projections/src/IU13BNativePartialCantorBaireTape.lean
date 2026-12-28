import IU13BNativeCantorBaireTape
import IU13BNativeNORInclusion
import IU13BNativeFrozenFourthBody

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14500000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Rise

variable {M : ZFCModel.{0}}

def PartialTape (M : ZFCModel.{0}) (q n c w b : M.obj) :=
  M.sub w n ∧ M.Map b n M.omega ∧
    (∀ j, M.mem j n → (M.mem j w ↔ ∃ k, PairAt M q c j M.one k)) ∧
    ∀ j, M.mem j n → TapeRead M q c j (M.app b j)

variable {q n c w b : M.obj}

private theorem pair_inputs (p : Pairing M q) {a k j : M.obj} (h : PairAt M q c j a k) :
    M.mem a M.omega ∧ M.mem k M.omega := by
  obtain ⟨P,pp,pm,_⟩ := p
  obtain ⟨_,_,rfl,_,e⟩ := h
  obtain ⟨i,j,iw,jw,h⟩ := (pp _).mp (pair_domain pm e).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
  exact ⟨iw,jw⟩

private theorem partial_pair_unique (p : Pairing M q) (cm : M.Map c n M.omega)
    {j a b x y : M.obj} (h : PairAt M q c j a b) (g : PairAt M q c j x y) :
    a = x ∧ b = y := by
  obtain ⟨P,_,pm,pi⟩ := p
  obtain ⟨_,l,rfl,cu,qu⟩ := h
  obtain ⟨_,r,rfl,cv,qv⟩ := g
  have e := (map_at cm cu).symm.trans (map_at cm cv)
  exact ordered_inj (M := M) (pi _ _ (pair_domain pm qu).1 (pair_domain pm qv).1
    ((map_at pm qu).trans (e.trans (map_at pm qv).symm)))

private theorem partial_read_unique (p : Pairing M q) (cm : M.Map c n M.omega)
    {j x y : M.obj} (a : TapeRead M q c j x) (b : TapeRead M q c j y) : x = y := by
  rcases a with ⟨_,a⟩|⟨na,e⟩ <;> rcases b with ⟨_,b⟩|⟨nb,f⟩
  · exact (partial_pair_unique p cm a b).2
  · exact (nb ⟨_,_,a⟩).elim
  · exact (na ⟨_,_,b⟩).elim
  · exact e.trans f.symm

/-- Direct actual decoding of a finite prefix: no external finite
list or unspecified completion is used. -/
theorem partial_tape_decode (p : Pairing M q) (cm : M.Map c n M.omega) :
    ∃ u s, PartialTape M q n c u s := by
  obtain ⟨u,ur⟩ := M.cut n (push q (push c (M.env M.one)))
    (fun v => ∃ k, PairAt M (v 1) (v 2) (v 0) (v 3) k) (by unfold PairAt; sets16410)
  change ∀ j, M.mem j u ↔ M.mem j n ∧ ∃ k, PairAt M q c j M.one k at ur
  obtain ⟨s,sr⟩ := M.relate n M.omega (push q (push c (M.env M.empty)))
    (fun s => (∃ a, PairAt M (s 2) (s 3) (s 0) a (s 1)) ∨
      (¬∃ a k, PairAt M (s 2) (s 3) (s 0) a k) ∧ s 1 = s 4) (by unfold PairAt; sets16410)
  change M.Rel n M.omega s (TapeRead M q c) at sr
  obtain ⟨sm,rr⟩ := sr.map (fun j _ => by
    have ex : ∃ k, M.mem k M.omega ∧ TapeRead M q c j k := by
      by_cases valid : ∃ a k, PairAt M q c j a k
      · obtain ⟨a,k,g⟩ := valid
        exact ⟨k,(pair_inputs p g).2,.inl ⟨a,g⟩⟩
      · exact ⟨_,M.laws.infinity.1.1,.inr ⟨valid,rfl⟩⟩
    obtain ⟨v,vw,pv⟩ := ex
    exact ⟨v,vw,pv,fun _ _ q => partial_read_unique p cm q pv⟩)
  exact ⟨u,s,fun _ h => ((ur _).mp h).1,sm,
    (fun _ jw => (ur _).trans (and_iff_right jw)),rr⟩

/-- The original finite decoded paths agree literally with the
corresponding prefixes of a full tape in the same model. -/
theorem partial_tape_of_full (p : Pairing M q)
    {c₀ w₀ b₀ : M.obj} (nw : M.mem n M.omega)
    (cm : M.Map c M.omega M.omega) (c₀m : M.Map c₀ n M.omega)
    (sub : M.sub c₀ c) (part : PartialTape M q n c₀ w₀ b₀) (full : Tape M q c w b) :
    same M n w w₀ ∧ M.sub b₀ b := by
  have samePair {i a k : M.obj} (inN : M.mem i n) :
      PairAt M q c₀ i a k ↔ PairAt M q c i a k := by
    constructor
    · rintro ⟨u,v,e,h,k⟩
      exact ⟨u,v,e,sub _ h,k⟩
    · rintro ⟨u,v,e,h,k⟩
      have t := (c₀m.2 _ inN).2
      have eq := (map_at cm (sub _ t)).symm.trans (map_at cm h)
      exact ⟨u,v,e,eq ▸ t,k⟩
  constructor
  · intro i hi
    exact (full.2.2.1 _ (M.omega_ord.1 _ nw _ hi)).trans
      ((exists_congr fun _ => (samePair hi).symm).trans (part.2.2.1 _ hi).symm)
  · intro j hj
    obtain ⟨i,inN,rfl⟩ := part.2.1.1 _ hj
    have x := part.2.2.2 _ inN
    have y := full.2.2.2 _ (M.omega_ord.1 _ nw _ inN)
    have move {k : M.obj} : TapeRead M q c₀ i k ↔ TapeRead M q c i k :=
      or_congr (exists_congr fun _ => samePair inN)
        (and_congr_left fun _ => not_congr (exists_congr fun _ => exists_congr fun _ => samePair inN))
    have eq := partial_read_unique p cm (move.mp x) y
    exact eq.symm ▸ (full.2.1.2 _ (M.omega_ord.1 _ nw _ inN)).2

/-- The fourth-prefix decoders are functional on the original finite
code, so choices of actual internal graph cannot affect SupportAgreement. -/
theorem partial_tape_unique (p : Pairing M q) (cm : M.Map c n M.omega)
    {w' b' : M.obj} (a : PartialTape M q n c w b) (a' : PartialTape M q n c w' b') :
    w = w' ∧ b = b' := by
  refine ⟨M.laws.ext _ _ (fun i => ?_),map_eq a.2.1 a'.2.1 (fun i ni => ?_)⟩
  · exact ⟨fun wi => (a'.2.2.1 _ (a.1 _ wi)).mpr ((a.2.2.1 _ (a.1 _ wi)).mp wi),
      fun wi => (a.2.2.1 _ (a'.1 _ wi)).mpr ((a'.2.2.1 _ (a'.1 _ wi)).mp wi)⟩
  · exact partial_read_unique p cm (a.2.2.2 _ ni) (a'.2.2.2 _ ni)

variable {E : ZFCModel.{0}} (e : Inclusion M E)

private theorem code_app {g U V a : M.obj} (m : M.Map g U V) (h : M.mem a U) :
    E.app (e.j g) (e.j a) = e.j (M.app g a) :=
  map_at (lift_map e m) ((e.graph _ _ _).mpr (m.2 _ h).2)

private theorem old_nat {a : E.obj} (h : E.mem a E.omega) :
    ∃ y, M.mem y M.omega ∧ e.j y = a := (e.members _ _).mp (e.natural.symm ▸ h)

private theorem pair_at_old_iff (cm : M.Map c n M.omega)
    {j a k : M.obj} (jn : M.mem j n) :
    PairAt E (e.j q) (e.j c) (e.j j) (e.j a) (e.j k) ↔ PairAt M q c j a k := by
  constructor
  · rintro ⟨_,v,rfl,cv,qv⟩
    rw [←map_at (lift_map e cm) cv,code_app e cm jn,←e.ordered] at qv
    exact ⟨_,_,rfl,(cm.2 _ jn).2,(e.graph _ _ _).mp qv⟩
  · rintro ⟨_,v,rfl,cv,qv⟩
    exact ⟨_,_,rfl,(e.graph _ _ _).mpr cv,by rw [←e.ordered,e.graph]; exact qv⟩

/-- Exactly the same original finite combined tape code has exactly
the same two decoded prefixes under the actual model inclusion. -/
theorem partial_tape_image (p : Pairing M q) (cm : M.Map c n M.omega)
    (read : PartialTape M q n c w b) :
    PartialTape E (e.j q) (e.j n) (e.j c) (e.j w) (e.j b) := by
  have p' := pairing_image e p
  have one : e.j M.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have sub : E.sub (e.j w) (e.j n) := by
    intro x hx
    obtain ⟨j,jw,rfl⟩ := (e.members _ _).mp hx
    exact (e.mem _ _).mpr (read.1 _ jw)
  have bm : E.Map (e.j b) (e.j n) E.omega := by
    rw [←e.natural]
    exact lift_map e read.2.1
  refine ⟨sub,bm,?_,?_⟩
  · intro j jn
    obtain ⟨i,inN,rfl⟩ := (e.members _ _).mp jn
    rw [e.mem,read.2.2.1 _ inN]
    constructor
    · rintro ⟨k,kr⟩
      rw [←one]
      exact ⟨e.j k,(pair_at_old_iff e cm inN).mpr kr⟩
    · rintro ⟨k,kr⟩
      obtain ⟨j,_,rfl⟩ := old_nat e (pair_inputs p' kr).2
      rw [←one] at kr
      exact ⟨j,(pair_at_old_iff e cm inN).mp kr⟩
  · intro j jn
    obtain ⟨i,inN,rfl⟩ := (e.members _ _).mp jn
    rw [code_app e read.2.1 inN]
    rcases read.2.2.2 _ inN with ⟨k,kr⟩|⟨no,e0⟩
    · exact .inl ⟨e.j k,(pair_at_old_iff e cm inN).mpr kr⟩
    · refine .inr ⟨?_,(congrArg e.j e0).trans e.zero⟩
      rintro ⟨a,k,kr⟩
      obtain ⟨u,_,rfl⟩ := old_nat e (pair_inputs p' kr).1
      obtain ⟨v,_,rfl⟩ := old_nat e (pair_inputs p' kr).2
      exact no ⟨u,v,(pair_at_old_iff e cm inN).mp kr⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
