module
public import ECCountCurveDepthDimension16
public import ECCountTameReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Uniform EAC.ResultI.Count.HP.Geo EAC.ResultI.Count.HP.Uniform.Generic14 EACJensen16
variable {m p:ℕ}
def CloseAt (A:Set (Space m))(z:Space m):Prop:=∀r:ℝ,0<r→∃y:Space m,Local.box y z r ∧ y∈A
theorem close_iff (A:Set (Space m))(z:Space m):CloseAt A z ↔ z∈closure A:=by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r rp;obtain ⟨y,ne,hy⟩:=h r rp;exact ⟨y,hy,dist_comm z y ▸ (Local.box_iff rp).mp ne⟩
  · intro h r rp;obtain ⟨y,hy,near⟩:=h r rp;exact ⟨y,(Local.box_iff rp).mpr (dist_comm y z ▸ near),hy⟩
theorem close_coded {P:Space p→Space m→Prop}(hP:codedFibres P):codedFibres fun x z=>CloseAt {v|P x v} z:=by
  intro α U x z hx hz
  apply allR;apply imp (lt (c 0) (fresh true _))
  apply exV
  exact (Local.box_form (freshV true _ m) (fun j=>old (w (hz j)) m) (old (fresh true U) m)).conj
    (hP (fun i=>old (w (hx i)) m) (freshV true _ m))
def cutCode (eq up out:Space p→Space m→Prop)(q:Space p)(z:Space m):Prop:=
  eq q z ∧ CloseAt {v|up q v} z ∧ CloseAt {v|out q v} z
theorem cut_coded {eq up out:Space p→Space m→Prop}(e:codedFibres eq)(u:codedFibres up)(o:codedFibres out):
    codedFibres (cutCode eq up out):=by
  intro X U x z hx hz
  exact (e hx hz).conj (((close_coded u) hx hz).conj ((close_coded o) hx hz))
abbrev Mark (p m:ℕ):=Fin p ⊕ (Fin m ⊕ Unit)
def enlarge (mid:Space m)(r:ℝ)(u:Space m):Space m:=fun i=>mid i+r*u i
def setup (q:Space p)(mid:Space m)(r:ℝ):Mark p m→ℝ:=Sum.elim q (Sum.elim mid (fun _=>r))
def clip (P:Space p→Space m→Prop)(v:Mark p m→ℝ):Set (Space m):=
  {u|inBox u ∧ P (v∘Sum.inl) (enlarge (fun j=>v (.inr (.inl j))) (v (.inr (.inr ()))) u)}
theorem clip_format {P:Space p→Space m→Prop}(h:codedFibres P):Format true (clip P):=by
  apply format_of;intro X U x z hx hz
  refine (Uniform.box_form hz).conj (h (fun j=>hx (.inl j)) ?_)
  intro j
  change Expr true U (fun a=>(x a (.inr (.inl j)) + x a (.inr (.inr ())) * z a j :ℝ))
  simpa only [Complex.ofReal_add,Complex.ofReal_mul] using (hx (.inr (.inl j))).add ((hx (.inr (.inr ()))).mul (hz j))
theorem uniform_clipped_net {P:Space p→Space m→Prop}(h:codedFibres P):
    ∃K B:ℕ,∀q:Space p,∀mid:Space m,∀r:ℝ,DimLE 1 (clip P (setup q mid r))→
    ∀N:ℕ,0<N→∃c:Fin K→Fin N→Space m,∀u∈clip P (setup q mid r),∃i j,∀k,
    |enlarge mid r u k-c i j k|≤|r| * ((N:ℝ)⁻¹*B):=by
  let A:Set (Set (Space m)):={S|DimLE 1 S ∧ ∃q:Mark p m→ℝ,clip P q=S}
  have f:Family true A:=⟨Mark p m,inferInstance,clip P,clip_format h,fun _ a=>a.2⟩
  obtain ⟨K,B,H⟩:=bounded_family_net A f (fun _ h=>h.1) (by rintro _ ⟨_,q,rfl⟩ u hu;exact hu.1)
  refine ⟨K,B,?_⟩;intro q mid r dim N np
  obtain ⟨c,hc⟩:=H (clip P (setup q mid r)) ⟨dim,setup q mid r,rfl⟩ N np
  refine ⟨fun i j=>enlarge mid r (c i j),?_⟩
  intro u hu;obtain ⟨i,j,v⟩:=hc u hu
  refine ⟨i,j,fun k=>?_⟩
  simp only [enlarge,add_sub_add_left_eq_sub,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (v k) (abs_nonneg _)
end EAC.ResultI.Weighted15.BoundaryNet
end
