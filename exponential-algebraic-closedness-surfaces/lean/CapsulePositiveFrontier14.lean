module
public import CapsulePositiveOps14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A I:Type} {d n m w:ℕ}
theorem ball_code (d:ℕ) : Format false (fun q:Fin 1→ℝ=>closedBall (0:Space d) (q 0)) := by
  apply format_of;intro α U q z hq hz
  have le {f g:α→ℝ} (hf:T false U f) (hg:T false U g) : Form false U (fun a=>f a≤g a):=
    (Uniform.lt hg hf).neg.congr (fun _=>not_lt)
  have r:=hq 0
  have l:=le (Uniform.c 0) r
  have l' (i:Fin d):Form false U (fun a=> -q a 0≤z a i):=by
    simpa using le (Uniform.sub (Uniform.c 0) r) (hz i)
  apply (l.conj (Form.all _ (fun i=>(l' i).conj (le (hz i) r)))).congr
  intro a;simp only [mem_closedBall,dist_zero_right];constructor
  · rintro ⟨pos,h⟩;exact (pi_norm_le_iff_of_nonneg pos).mpr (fun i=>abs_le.mpr (h i))
  intro h;have pos:0≤q a 0:=(norm_nonneg _).trans h
  exact ⟨pos,fun i=>abs_le.mp ((pi_norm_le_iff_of_nonneg pos).mp h i)⟩

theorem Banked.close {F:A→Set (Space d)} (h:Banked F) : Banked (fun a=>closure (F a)) := by
  obtain ⟨k,C,H⟩:=h
  let Y:Type:=(Option (Fin k)→ℝ)×ℝ×ℝ
  have rb:Raw (radiusBank C.set):=(C.raw.reparam (fun v:Y=>v.1)).inter
      (Raw.algebraic (tubeForm (ball_code d)) (fun v:Y=>Option.elim' v.2.2 (fun _:Fin 1=>v.2.1)))
  exact rb.flatten (fun a=>(H a).closure)
theorem Positive.close {S:Set (Space d)} (h:Positive S):Positive (closure S):=
  (h.const Unit).close.member ()

theorem raw_projection [Fintype I] (e:Fin m→Bool) (j:Fin m→Fin w) (o:Fin d→Fin w)
    {D:(I→ℝ)→Set (Space (w+m))} (hd:Format false D) : Raw (Strata14.rawSet e j o D) := by
  let R:=fun (v:I→ℝ) (u:Space (w+m)) (z:Space d)=>u∈D v ∧ source u∘o=z
  have h:Semirel R:=by
    intro α U q x y hq hx hy
    exact (evalFormat hd hq hx).conj ((Form.all _ (fun i=>Uniform.eq (hx ((o i).castAdd _)) (hy i))).congr (fun _=>funext_iff.symm))
  have raw:=Raw.of_leaf e j h id
  convert! raw using 1;funext q;ext z;simp [Strata14.rawSet,R,source_lift]

theorem Banked.frontierCover {F:A→Set (Space d)} (h:Banked F) :
    ∃D:A→Set (Space d),Banked D ∧ ∀a, IsClosed (D a) ∧ IsNowhereDense (D a) ∧ frontier (F a)⊆D a := by
  obtain ⟨k,C,H⟩:=h
  obtain ⟨V,vf,ds,hv⟩:=Strata14.capsule_frontier C
  let E:=Strata14.rawSet C.tags C.axis C.out V
  have raw:Raw E:=raw_projection _ _ _ vf
  choose D hd rest using fun a=>positive_envelope ds.cuts (fun q=>(hv q).2.1) (fun q=>(hv q).2.2) (H a)
  let Y:Type:=(Option (Fin k)→ℝ)×ℝ
  have rb:Raw (fun t:Y=>E t.1∩closedBall (0:Space d) t.2):=(raw.reparam Prod.fst).inter
    (Raw.algebraic (ball_code d) (fun (v:Y) (_:Fin 1)=>v.2))
  exact ⟨D,rb.flatten hd,rest⟩

theorem Positive.frontierCover {S:Set (Space d)} (h:Positive S) :
    ∃D:Set (Space d),Positive D ∧ IsClosed D ∧ IsNowhereDense D ∧ frontier S⊆D := by
  obtain ⟨D,H,ok⟩:=(h.const Unit).frontierCover
  exact ⟨_,H.member (),ok ()⟩

theorem Positive.affineSections [Fintype I] {S:Set (Space n)} (h:Positive S)
    {R:(I→ℝ)→Space n→Space d→Prop} (H:Semirel R) : ∃K,∀q,PieceCover K (relImage R q S) :=
  ((h.const (I→ℝ)).rel H id).pieces
theorem Positive.fibres {S:Set (Space (n+1))} (h:Positive S) : ∃K,∀q:Space n,PieceCover K {t:ℝ|Local.put t q∈S} := by
  let R:=fun (q:Space n) (z:Space (n+1)) (u:Space 1)=>z=Local.put (u 0) q
  have f:Semirel R:=by
    intro α U q z u hq hz hu
    apply (Form.all _ (fun i:Fin (n+1)=>Uniform.eq (hz i) (putTerms (hu 0) hq i))).congr
    intro a;exact funext_iff.symm
  obtain ⟨K,H⟩:=h.affineSections f
  refine ⟨K,fun q=>?_⟩
  have im:=pieces_image (H q) (continuous_apply (0:Fin 1)).continuousOn
  convert! im using 1
  ext t;constructor
  · intro ht;exact ⟨fun _=>t,⟨Local.put t q,ht,rfl⟩,rfl⟩
  rintro ⟨u,⟨z,hz,eq⟩,rfl⟩;change z=Local.put (u 0) q at eq;change Local.put (u 0) q∈S;rwa [←eq]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
