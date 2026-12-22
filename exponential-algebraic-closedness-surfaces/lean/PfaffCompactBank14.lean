module
public import PfaffLambdaGeometry14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns Uniform.Generic14 Compile
variable {I β:Type} {d m n k:ℕ}

structure Capsule (I:Type) (d:ℕ) where
  width : ℕ
  arity : ℕ
  tags : Fin arity→Bool
  axis : Fin arity→Fin width
  out : Fin d→Fin width
  guard : (Option I→ℝ)→Set (Space (width+arity))
  format : Format false guard
  compact : ∀v,IsCompact {w:Space width|lift tags axis w∈guard v}

def Capsule.set (T:Capsule I d) (v:Option I→ℝ) :=
  (fun w:Space T.width=>w∘T.out) '' {w|lift T.tags T.axis w∈T.guard v}
theorem Capsule.cp (T:Capsule I d) v : IsCompact (T.set v) :=
  (T.compact _).image (continuous_pi fun i=>continuous_apply (T.out i))

def Exhausts (T:Capsule I d) (S:(I→ℝ)→Set (Space d)) : Prop :=
  ∀q, Monotone (fun n:ℕ=>T.set (Lift14.time q n)) ∧ S q=⋃n:ℕ,T.set (Lift14.time q n)

theorem Exhausts.obtained {T:Capsule I d} {S:(I→ℝ)→Set (Space d)} (ht:Exhausts T S) (q:I→ℝ) :
    Obtained T.set (S q) := by
  refine ⟨fun i _=>Lift14.time q i,fun i=>T.set (Lift14.time q i),fun i _=>(T.cp _).isBounded,
    fun _=>T.cp _,fun _=>?_,(ht q).1,(ht q).2⟩
  simp only [hausdorffEDist_self];exact tendsto_const_nhds

/-- Closed simultaneous slack witnesses encode all permitted signs, independently
of the radius.  The only clipping is an ordinary coordinate box in the actual
expanded witness space; thus bounded intervals never lose any finite witness. -/
def radiusGuard {N:ℕ} (_e:Fin m→Bool) (_j:Fin m→Fin N) (P:Fin k→ParamPoly I (N+m))
    (Q:(Fin k→Fin 3)→Prop) (v:Option I→ℝ) : Set (Space ((N+k)+m)) :=
  {z | (∀i:Fin (N+k),z (i.castAdd m)∈Icc (-v none) (v none)) ∧
    ∃s:{t:Fin k→Fin 3//Q t},∀i,readPoly (slackRow s.val P i) (v∘some) z=0}

theorem radius_format {N:ℕ} (e:Fin m→Bool) (j:Fin m→Fin N) (P:Fin k→ParamPoly I (N+m))
    (Q:(Fin k→Fin 3)→Prop) : Format false (radiusGuard e j P Q) := by
  classical
  apply format_of;intro α U v z hv hz
  have le {f g:α→ℝ} (hf:T false U f) (hg:T false U g):Form false U (fun a=>f a≤g a) :=
    (Uniform.lt hg hf).neg.congr (fun _=>not_lt)
  apply Form.conj
  · apply Form.all;intro i
    exact (le (by simpa using (Uniform.sub (Uniform.c 0) (hv none))) (hz (i.castAdd m))).conj (le (hz _) (hv none))
  have allN:=Form.all (fun a (s:{t:Fin k→Fin 3//Q t})=>¬∀i,readPoly (slackRow s.val P i) (v a∘some) (z a)=0)
    (fun s=>(Form.all _ (fun i=>Uniform.eq (read_term (slackRow s.val P i) (fun t=>hv (some t)) hz) (Uniform.c 0))).neg)
  exact allN.neg.congr (fun _=>by simp)

def sliceZ {N:ℕ} (e:Fin m→Bool) (j:Fin m→Fin N) (P:Fin k→ParamPoly I (N+m)) (Q:(Fin k→Fin 3)→Prop) q :=
  ⋃s:{t:Fin k→Fin 3//Q t}, Z e (fun i=>(j i).castAdd k) (slackRow s.val P) q

theorem slice_closed {N:ℕ} (e:Fin m→Bool) (j:Fin m→Fin N) (P:Fin k→ParamPoly I (N+m))
    (Q:(Fin k→Fin 3)→Prop) q : IsClosed (sliceZ e j P Q q) := by
  classical
  apply isClosed_iUnion_of_finite;intro s
  have eq:Z e (fun i=>(j i).castAdd k) (slackRow s.val P) q=
      ⋂i, {w|readPoly (slackRow s.val P i) q (lift e (fun l=>(j l).castAdd k) w)=0} := by ext; simp [Z]
  rw [eq];apply isClosed_iInter;intro i
  exact isClosed_eq ((eval_cont _).comp (sm e _ 1).continuous) continuous_const

theorem radius_eq {N:ℕ} (e:Fin m→Bool) (j:Fin m→Fin N) (P:Fin k→ParamPoly I (N+m))
    (Q:(Fin k→Fin 3)→Prop) (v:Option I→ℝ) :
    {w:Space (N+k)|lift e (fun l=>(j l).castAdd k) w∈radiusGuard e j P Q v} =
      Set.pi univ (fun _=>Icc (-v none) (v none)) ∩ sliceZ e j P Q (v∘some) := by
  ext w;simp only [radiusGuard,mem_ofPred_eq,lift,Fin.append_left,mem_inter_iff,Set.mem_pi,mem_univ,true_implies,sliceZ,mem_iUnion,Z]

theorem raw_capsule {N:ℕ} (e:Fin m→Bool) (j:Fin m→Fin N)
    {F:(I→ℝ)→Set (Space (N+m))} (hF:Format false F) (o:Fin d→Fin N) :
    ∃T:Capsule I d,Exhausts T (fun q=>(fun w:Space N=>w∘o) '' {w|lift e j w∈F q}) := by
  classical
  obtain ⟨k,P,Q,H⟩:=signs_of_format hF
  let t : Capsule I d := {
    width := N+k
    arity := m
    tags := e
    axis := fun i=>(j i).castAdd k
    out := fun i=>(o i).castAdd k
    guard := radiusGuard e j P Q
    format := radius_format e j P Q
    compact := fun v=>by
      rw [radius_eq];exact (isCompact_univ_pi fun _=>isCompact_Icc).inter_right (slice_closed ..) }
  refine ⟨t,fun q=>⟨?_,?_⟩⟩
  · intro a b hab
    apply image_mono
    rw [radius_eq,radius_eq];apply inter_subset_inter_left
    intro w hw i hu
    have h:=hw i hu;change w i∈Icc (-(a:ℝ)) a at h
    change w i∈Icc (-(b:ℝ)) b
    have h':(a:ℝ)≤b:=by exact_mod_cast hab
    exact ⟨(neg_le_neg h').trans h.1,h.2.trans h'⟩
  ext y;constructor
  · rintro ⟨w,hw,rfl⟩
    let s:Fin k→Fin 3:=fun i=>sgn3 (readPoly (P i) q (lift e j w))
    have acc:Q s:=(H (q,lift e j w)).mp hw
    choose u hu using fun i=>(slack_iff (s i) _).mpr (rfl:(sgn3 (readPoly (P i) q (lift e j w)))=s i)
    let v:=Fin.append w u
    have prv:Compile.prv k v=w:=by funext i;exact Fin.append_left _ _ _
    have extu:Compile.extra N v=u:=by funext i;exact Fin.append_right _ _ _
    obtain ⟨b,hb⟩:=exists_nat_ge ‖v‖
    apply mem_iUnion.mpr;refine ⟨b,v,?_,?_⟩
    · change v∈{w|_};rw [radius_eq]
      refine ⟨fun i _=>?_,mem_iUnion.mpr ⟨⟨s,acc⟩,fun i=>?_⟩⟩
      · exact abs_le.mp ((norm_le_pi_norm v i).trans hb)
      change readPoly _ q _=0
      rw [read_row,prv,extu];exact hu i
    funext i;exact Fin.append_left _ _ _
  intro hy;obtain ⟨b,⟨v,hv,rfl⟩⟩:=mem_iUnion.mp hy
  change v∈{w|_} at hv
  rw [radius_eq] at hv
  obtain ⟨s,hs⟩:=mem_iUnion.mp hv.2
  refine ⟨Compile.prv k v,?_,rfl⟩
  apply (H (q,lift e j (Compile.prv k v))).mpr
  have sig:∀i,sgn3 (readPoly (P i) q (lift e j (Compile.prv k v)))=s.val i:=by
    intro i;apply (slack_iff _ _).mp;refine ⟨Compile.extra N v i,?_⟩
    rw [←read_row];exact hs i
  exact (funext sig).symm ▸ s.prop

open Tape14

theorem program_capsule (p:Program β) (ρ:β→I⊕Fin d) :
    ∃T:Capsule I d,Exhausts T (fun q=>{z|p.run (env ρ q z)=0}) := by
  obtain ⟨T,ht⟩:=raw_capsule (tags p) (ins d (length p)) (tape_format p ρ) (orig d (length p))
  refine ⟨T,fun q=>?_⟩
  simpa only [program_image] using ht q

theorem qf_capsule {φ:base.BoundedFormula β n} (hf:φ.IsQF) (ρ:β→I⊕Fin d) (σ:Fin n→I⊕Fin d) :
    ∃T:Capsule I d,Exhausts T (fun q=>{z|φ.Realize (env ρ q z) (env σ q z)}) := by
  obtain ⟨p,hp⟩:=program_of_qf hf
  obtain ⟨T,ht⟩:=program_capsule p (Sum.elim ρ σ)
  refine ⟨T,fun q=>⟨(ht q).1,Eq.trans ?_ (ht q).2⟩⟩
  ext z;rw [mem_ofPred_eq,mem_ofPred_eq,hp]
  have eq : Sum.elim (env ρ q z) (env σ q z) = env (Sum.elim ρ σ) q z := by funext i;cases i <;> rfl
  rw [eq]

def Capsule.project {s:ℕ} (T:Capsule I d) (π:Fin s→Fin d) : Capsule I s :=
  { T with out:=T.out∘π }
theorem Capsule.set_project {s:ℕ} (T:Capsule I d) (π:Fin s→Fin d) (v:Option I→ℝ) :
    (T.project π).set v=(fun z:Space d=>z∘π) '' T.set v := by simp only [Capsule.set,image_image];rfl
theorem Exhausts.project {s:ℕ} {T:Capsule I d} {S:(I→ℝ)→Set (Space d)} (ht:Exhausts T S) (π:Fin s→Fin d) :
    Exhausts (T.project π) (fun q=>(fun z:Space d=>z∘π) '' S q) := by
  intro q;simp only [Capsule.set_project]
  exact ⟨fun _ _ hij=>image_mono ((ht q).1 hij),by rw [(ht q).2,image_iUnion]⟩

/-- All QF fibres with any finite block of existential witnesses are projections
of an increasing exhaustion by genuine compact semialgebraically cut exp/atan
leaf graphs. The guard and coordinate projection are fixed *before* q. -/
theorem existential_capsule {s:ℕ} {φ:base.BoundedFormula β n} (hf:φ.IsQF)
    (ρ:β→I⊕Fin d) (σ:Fin n→I⊕Fin d) (π:Fin s→Fin d) :
    ∃T:Capsule I s,Exhausts T (fun q=>(fun z:Space d=>z∘π) '' {z|φ.Realize (env ρ q z) (env σ q z)}) := by
  obtain ⟨T,ht⟩:=qf_capsule hf ρ σ
  exact ⟨T.project π,ht.project π⟩

theorem Capsule.uniform_pieces [Fintype I] (T:Capsule I d) :
    ∃K,∀S,Obtained T.set S→PieceCover K S := by
  obtain ⟨K,h⟩:=zeros_pieces_to_cuts (all_lengths _) T.tags T.axis T.format
  refine ⟨K,fun _ O=>O.pieces (fun q=>?_ )⟩
  exact pieces_image (h q) (continuous_pi (fun j=>continuous_apply (T.out j))).continuousOn

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
