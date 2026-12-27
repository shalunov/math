import IU881Uniform
/-! Select a finite bank of cylinders with failure mass smaller
than half the retained mass. The bank is a single internal word. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

variable {U : Real M} {i₀ b d : N M}

def ballot (G : Fn M) (t m i b n : N M) (x : Real M) :=
  Mask t (Cyl x m) ∧ ¬ voted G i b n x

theorem ballotR (a : Inside G) (t m i b n : N M) : Region M (ballot G t m i b n) := by
  intro Γ A x u
  have w := cylD u (Num.const m)
  exact ((w.lt (Num.const _)).and (((Num.const t).look w).eq (Num.const _)).neg).and
    (votedR a i b n u).neg

theorem ballotL (G : Fn M) (t i b : N M) (h : m ≤ n) :
    Local n (ballot G t m i b n) := by
  intro x y e d
  exact ⟨by rw [← cyl_eq (e.mono h)]; exact d.1, (votedL G i b n).neg x y e d.2⟩

def resultFits (G : Fn M) (k t m i b n : N M) :=
  m ≤ n ∧ stretch (size (ballot G t m i b n) n) k ≤ pow n

theorem true_vote (a : Inside G) (s : soundPiece U G c)
    (h : NearStage U 0 k m)
    (d : ExactMask l m (fun x => ¬stage U 0 m x)) (i : N M) :
    ∃ n, resultFits G k l m i (bit c i) n := by
  obtain ⟨n,e,r⟩ := complete_at a s i m
  refine ⟨n,e,ll (stretch_mono _ (size_mono (ballotR a _ _ _ _ _) (tailR U 0 m n) n ?_))
    (near_tail h e)⟩
  intro x v
  exact ⟨(r x).resolve_right v.2,from_slice (stageL _ _ _).neg ((d _).mp v.1)⟩

theorem correct_vote (a : Inside G) (s : soundPiece U G c)
    (big : ¬ Thin (fun x => ¬OpenAt U 0 x) k)
    (d : ExactMask l m (fun x => ¬stage U 0 m x))
    (f : resultFits G k l m i₀ b n) : b = bit c i₀ := by
  apply Classical.byContradiction; intro no
  obtain ⟨t,u⟩ := exact_mask (ballotR a l m i₀ b n) n
  have loc := ballotL G l i₀ b f.1
  apply big
  refine ⟨_,u.legal (ballotR a _ _ _ _ _) loc f.2,fun x hx => ?_⟩
  apply (finiteOpen_eq _ _ _).mpr; apply (u.bans loc x).mpr
  refine ⟨(d _).mpr ⟨x,rfl,fun t => hx (stage_open _ t)⟩,?_⟩
  rintro ⟨j,_,e⟩
  rcases (s _ hx i₀).1 j with v|v
  · exact sn _ (e.symm.trans v)
  exact no (injS (e.symm.trans v))

theorem majority_bank (a : Inside G) (s : soundPiece U G c) (b : ¬ Fair M (OpenAt U 0)) :
    ∃ k t m, ∀ i v, (∃ n, resultFits G k t m i v n) ↔ v = bit c i := by
  obtain ⟨k,q⟩ : ∃ k, ¬ Thin (fun x => ¬OpenAt U 0 x) k := by
    apply Classical.byContradiction; intro no
    exact b ((thin_to_fair (p:=fun x => ¬OpenAt U 0 x)
      (fun k => Classical.byContradiction fun e => no ⟨k,e⟩)).mono fun _ e => not_not.mp e)
  obtain ⟨m,h⟩ := near_stage U 0 k
  obtain ⟨t,d⟩ := exact_mask (P:=fun x => ¬ stage U 0 m x) (fun x => (stageR _ _ _ x).neg) m
  exact ⟨k,t,m,fun i v => ⟨fun ⟨_,e⟩ => correct_vote a s q d e,
    fun e => e.symm ▸ true_vote a s h d i⟩⟩

end IU881.Freeze
