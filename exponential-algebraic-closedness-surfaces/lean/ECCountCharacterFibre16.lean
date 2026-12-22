module
public import ECCountModulusTransport16
public import LogLocus
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Algebra
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
abbrev PointTest (P:Set (Vec n)):=PlaceConstructible (BP n) (fun φ=>slot φ∈P)

theorem test_fixed_closed {W:Set (Point n)}(cl:ClosedG W)(a:Vec n):
    PointTest {y|(a,y)∈W}:=by
  classical
  obtain ⟨F,eq⟩:=equations_fin cl
  let k:Coord n→BP n := Sum.elim (fun i=>C (a i)) X
  have co (φ:BP n→ₐ[ℂ]ℂ): (fun i=>φ (k i))=coords (a,slot φ):=by
    funext i;cases i with
    | inl i=>simp [k,coords]
    | inr i=>rfl
  have tor:PlaceConstructible (BP n) (fun φ=>Torus (slot φ)):=all_test _ (fun i=>neq_zero_test (X i))
  have van:PlaceConstructible (BP n) (fun φ=>∀i:↥F, φ (aeval k i.val)=φ 0):=all_test _ (fun i=>equal_test _ _)
  apply (tor.and van).congr;intro φ
  change (_ ∧ _) ↔ (a,slot φ)∈W
  rw [eq]
  apply and_congr_right;intro _
  simp only [MvPolynomial.comp_aeval_apply,co,map_zero,Subtype.forall]
  rfl

theorem test_lifts (S:Set (Vec n)) (good:PointTest S)(tor:∀y∈S,Torus y)
    (B:Rows d n)(I:Type) [Fintype I] :
    PointTest {u|∃e:I↪Vec n,∀j,e j∈S ∧monMap B (e j)=u}:=by
  classical
  let R:=BP d
  let T:=MvPolynomial (I×Fin n) R
  let source (a:I)(ω:T→ₐ[ℂ]ℂ):Vec n:=fun i=>ω (X (a,i))
  let base (ω:T→ₐ[ℂ]ℂ):Vec d:=slot (restrictPlace ω)
  let det(a:I)(v:Row n):T:=∏i,X (a,i) ^ (v i).toNat
  have det_eq(a:I)(v:Row n)(ω:T→ₐ[ℂ]ℂ):ω (det a v)=part v (fun _=>source a ω) 0:=by simp [det,part,source]
  have src (a:I):PlaceConstructible T (fun ω=>source a ω∈S):=by
    apply (good.pull (aeval (fun i=>X (a,i):Fin n→T))).congr
    intro ω;change (slot (ω.comp _)∈S) ↔ _
    have eq:slot (ω.comp (aeval (fun i=>X (a,i):Fin n→T)))=source a ω:=by funext i;simp [slot,source]
    rw [eq]
  let pred(a:I)(j:Fin d)(ω:T→ₐ[ℂ]ℂ):Prop:=ω (det a (B j))=ω (coeffInc R (I×Fin n) (X j)*det a (-B j))
  have cha(a:I)(j:Fin d):PlaceConstructible T (pred a j):=equal_test _ _
  have injp:PlaceConstructible T (fun ω=>Function.Injective (fun a=>source a ω)):=by
    let D:Type:={ab:I×I // ab.1≠ab.2}
    have cp(p:D):PlaceConstructible T (fun ω=>¬∀i:Fin n,ω (X (p.val.1,i))=ω (X (p.val.2,i))):=
      (all_test _ (fun _=>equal_test _ _)).not
    apply (all_test _ cp).congr;intro ω
    constructor
    · intro h a b e;by_contra neq
      exact h ⟨(a,b),neq⟩ (fun i=>congrFun e i)
    · intro h ab eq;exact ab.2 (h (funext eq))
  have allS:=all_test _ src
  have allCh:=all_test _ (fun a=>all_test _ (cha a))
  have cert:=((injp.and allS).and allCh).image (coeffInc R (I×Fin n))
  apply cert.congr;intro τ
  constructor
  · rintro ⟨ω,⟨⟨hin,hs⟩,hm⟩,eq⟩
    refine ⟨⟨fun a=>source a ω,hin⟩,fun a=>⟨hs a,?_⟩⟩
    funext j
    change chi (B j) (source a ω)=τ (X j)
    rw [chi_parts (B j) (fun _=>source a ω) 0 (tor _ (hs a))]
    apply (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (tor _ (hs a) i)))).mpr
    have e:=hm a j
    change ω (det a (B j))=ω (_*det a (-B j)) at e
    rw [map_mul,det_eq,det_eq] at e
    exact e.trans (congrArg (· * _) (DFunLike.congr_fun eq (X j)))
  · rintro ⟨e,he⟩
    let ω:=tuplePlace τ (fun p:I×Fin n=>e p.1 p.2)
    have read(a:I):source a ω=e a:=funext fun i=>congrFun (tuple_slot τ _) (a,i)
    have baseEq:ω.comp (coeffInc R (I×Fin n))=τ:=tuple_restrict τ _
    refine ⟨ω,⟨⟨?_,?_⟩,?_⟩,baseEq⟩
    · intro a b h;exact e.injective ((read a).symm.trans (h.trans (read b)))
    · intro a;rw [read];exact (he a).1
    · intro a j
      change ω (det a (B j))=ω (_*det a (-B j))
      rw [map_mul,det_eq,det_eq,read]
      have eq':ω (coeffInc R (I×Fin n) (X j))=τ (X j):=DFunLike.congr_fun baseEq _
      rw [eq']
      have h:=congrFun (he a).2 j
      change chi (B j) (e a)=τ (X j) at h
      rw [chi_parts (B j) (fun _=>e a) 0 (tor _ (he a).1)] at h
      exact (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (tor _ (he a).1 i)))).mp h
end EAC.ResultI.Phase15
end

