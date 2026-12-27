import SliceUnpair
namespace IU872.ZF.To823
open IU823FO Ops.Model
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {o : X}
local notation "ℕₘ" => N (face z)
local notation "ℬ" => BN z.ops
local notation "ℛ" => z.model.BR o
local notation "H" => z.model

def Compiled (o : X) (t : Fn (face z)) :=
  ∃ r : z.model.BR o, ∀ i, r (bn z i) = bn z (t i)

variable {f g t : Fn (face z)}
theorem compile_mu (hf : Compiled z o f)
    (h : ∀ i, f (cp i (t i)) = 0 ∧ ∀ j, j < t i → f (cp i j) ≠ 0) :
    Compiled z o t := by
  obtain ⟨u,ok⟩ := hf
  let r := u.comp (cantor z o)
  have spec (i j : ℕₘ) :
      r (z.model.bp (bn z i) (bn z j)) = bn z (f (cp i j)) := by
    unfold r
    rw [BR.comp_app,cp_br,ok]
  have test (a : ℬ) : ∃ n, r (z.model.bp a n) = z.model.bz := by
    refine ⟨bn z (t (num z a)),?_⟩
    exact (spec (num z a) _).trans (congrArg (bn z) (h _).1)
  obtain ⟨s,rule,hit⟩ := z.model.seek_total r test
  refine ⟨s,?_⟩
  intro i
  let n := num z (s (bn z i))
  have e : f (cp i n) = 0 := bn_inj z ((spec i n).symm.trans (hit _))
  have le := (total (t i) n).resolve_right (fun lt => (h i).2 n lt e)
  rcases le with g|lt
  · exact congrArg (bn z) g.symm
  · obtain ⟨k,w,enc,wk,ne⟩ := ((rule _ _).mp (s.app (bn z i))).2 _ lt
    have at0 := r.app (z.model.bp (bn z i) (bn z (t i)))
    rw [spec,(h i).1,bn_z] at at0
    obtain rfl := z.model.enc_val enc (z.model.benc (bn z i) (bn z (t i)))
    exact (ne (z.model.app_unique r.rt.1 wk at0)).elim

theorem compile_prim (hf : Compiled z o f) (hg : Compiled z o g) :
    Compiled z o (fun i => iter (f (lo i)) (fun j k => g (cp (lo i) (cp j k))) (hi i)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  let a := BR.L z.model o
  let b := BR.R z.model o
  let p := cantor z o
  let s := v.comp (p.comp (a.pair (p.comp b)))
  refine ⟨(u.prim s).comp (square z o),?_⟩
  intro i
  rw [BR.comp_app,square_br]
  apply br_trace z u s _ _ _ (hu _)
  intro j k
  simp only [s,a,b,p,BR.comp_app,BR.pair_app,BR.l,BR.r,cp_br,hv]

theorem compile_instruction {y : Fn (face z)} {W : X}
    (oracle : Compiled z o y) (tab : ∀ f, Table (M:=face z) W f → Compiled z o f)
    (inst : Instruction y W t) : Compiled z o t := by
  rcases inst with rfl|rfl|⟨a,rfl⟩|⟨u,hf,d⟩|⟨u,v,hf,hg,d⟩|⟨u,v,w,hf,hg,hh,rfl⟩
  · exact oracle
  · exact ⟨BR.I z.model o,fun i => BR.ii _⟩
  · exact ⟨z.model.brK o (bn z a),fun i => z.model.brK_app _ _⟩
  · have u' := tab _ hf
    obtain ⟨r,hr⟩ := u'
    rcases d with rfl|rfl|rfl|e
    · exact ⟨(BR.S z.model o).comp r,fun i => by rw [BR.comp_app,BR.s,hr,bn_s]⟩
    · exact ⟨(BR.L z.model o).comp ((square z o).comp r),
        fun i => by rw [BR.comp_app,BR.comp_app,hr,square_br,BR.l]⟩
    · exact ⟨(BR.R z.model o).comp ((square z o).comp r),
        fun i => by rw [BR.comp_app,BR.comp_app,hr,square_br,BR.r]⟩
    · exact compile_mu z (tab _ hf) e
  · obtain ⟨r,hr⟩ := tab _ hf
    obtain ⟨s,hs⟩ := tab _ hg
    rcases d with rfl|rfl|rfl
    · exact ⟨r.comp s,fun i => by rw [BR.comp_app,hs,hr]⟩
    · exact ⟨(cantor z o).comp (r.pair s),fun i => by rw [BR.comp_app,BR.pair_app,hr,hs,cp_br]⟩
    · exact compile_prim z (tab _ hf) (tab _ hg)
  · obtain ⟨r,hr⟩ := tab _ hf
    obtain ⟨s,hs⟩ := tab _ hg
    obtain ⟨l,hl⟩ := tab _ hh
    refine ⟨r.test s l,?_⟩
    intro i
    rw [z.model.br_test_iff,hr,hs,hl]
    dsimp only
    split
    · next e => exact .inl ⟨congrArg (bn z) e,rfl⟩
    · next e => exact .inr ⟨fun h => e (bn_inj z h),rfl⟩
end
end IU872.ZF.To823
