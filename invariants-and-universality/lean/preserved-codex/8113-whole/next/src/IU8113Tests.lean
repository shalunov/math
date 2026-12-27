import IU8113Tail

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


/-- The row numbered i is the printed layer i+1. The first program
enumerates increasing finite clopen approximations at every internal
stage. The second brackets the mass uniformly in layer and precision.
The parameter G indexes the rows, not necessarily computable from b. -/
def SchnorrTest (b : Real M) (G : M.obj) :=
  (∀ i, Cap (entry M G i) (S i) 1) ∧
  (∃ f : Fn M, Computes (bit b) f ∧ ∀ i : N M,
    (∀ n w, Mask (f (cp i n)) w → Level n w) ∧
    (∀ m n, m ≤ n → ∀ x, Banned (f (cp i m)) x → Banned (f (cp i n)) x) ∧
    (∀ x, OpenAt (entry M G i) 0 x ↔ ∃ n, Banned (f (cp i n)) x)) ∧
  (∃ d : Fn M, Computes (bit b) d ∧ ∀ i n : N M,
    FloorAt (entry M G i) n (d (cp i n)) ∧ Cap (entry M G i) n (S (d (cp i n))))

def SchnorrRandom (b r : Real M) :=
  ∀ G, SchnorrTest b G → ∃ i, ¬OpenAt (entry M G i) 0 r

def MovingSR (M : Model.{u}) (F : M.obj) :=
  ∃ c : Real M, ∀ b, TLe c b →
    ∃ r : Real M, M.mem r.v (read M F (degree b)) ∧ SchnorrRandom b r

theorem test_above (G : M.obj) (h : ∀ i, Cap (entry M G i) (S i) 1) :
    ∃ a : Real M, ∀ b, TLe a b → SchnorrTest b G := by
  let f := fun i => names (entry M G (lo i)) (hi i)
  let v := Num.norm (V.root M)
  have d : Inside f := graph_exists (namesD (entryD (V.const G) v.lo) v.hi)
  refine ⟨code f,fun b l => ?_⟩
  have u := codeRead d l
  refine ⟨h,⟨_,u.left.left,fun i => ?_⟩,⟨_,u.right,fun i n => ?_⟩⟩
  · have e (n) : ExactMask (lo (lo (f (cp i n)))) n (stage (entry M G i) 0 n) := by
      simp only [f,names,lo_cp,hi_cp,cell_spec]
    refine ⟨fun n w v' => hit_level (((e n) w).mp v'),?_,?_⟩
    · exact fun m n t x q => ((e _).bans (stageL _ _ _) x).mpr
        (stage_mono t x (((e _).bans (stageL _ _ _) x).mp q))
    intro x
    rw [covered]
    exact exists_congr fun n => ((e n).bans (stageL _ _ _) x).symm
  · simp only [f,names,lo_cp,hi_cp]
    obtain ⟨⟨m,w⟩,c⟩ := digit_spec (entry M G i) n
    exact ⟨reaches_floor w,c⟩

theorem prefix_cap {U : Real M} {k : N M} (e : Bound U k) :
    ∃ W : Real M, Cap W k 1 ∧ ∀ x, OpenAt W 0 x ↔ OpenAt U k x := by
  obtain ⟨W,g⟩ := mark_set (fun _ => Mark U k)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨W,fun n => ?_,fun x => by simp only [OpenAt,g]⟩
  exact ll (stretch_mono _ ((hit_count W 0 n).subset (hit_count U k n)
    (by rintro _ ⟨x,rfl,w,l,p,r⟩; exact ⟨x,rfl,w,l,(g _ _).mp p,r⟩)))
    ((bound_iff _ _).mp e n)

theorem test_for_null (ad : AD M) (B : M.obj)
    (t : Fair (fun r : Real M => ¬ M.mem (degree r) B)) :
    ∃ a : Real M, ∀ b, TLe a b → ∀ r, M.mem (degree r) B → ¬ SchnorrRandom b r := by
  let Q := fun i (W : Real M) => Cap W (S i) 1 ∧
    ∀ r : Real M, M.mem (degree r) B → OpenAt W 0 r
  have d : ChoiceDef M Q := by
    intro Γ A i x j v
    apply D.and (capD v j.s (Num.const _))
    apply D.allR
    let r := RV.view (V.last A)
    exact ((V.degree r).mem (V.const B)).imp (openD v.up (Num.const _) r)
  have e (i) : ∃ W, Q i W := by
    obtain ⟨U,g,h⟩ := fair_to_prefix t (S i)
    obtain ⟨W,p,q⟩ := prefix_cap g
    exact ⟨W,p,fun r a => (q r).mpr (h r (not_not.mpr a))⟩
  obtain ⟨G,u⟩ := real_choice ad d e
  obtain ⟨a,l⟩ := test_above G (fun i => (u i).1)
  refine ⟨a,fun b z r p s => ?_⟩
  obtain ⟨i,w⟩ := s G (l b z)
  exact w ((u i).2 r p)

theorem schnorr_to_images (ad : AD M)
    (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (h : MovingSR M F) : FullImages M F := by
  obtain ⟨c,p⟩ := h
  intro d hd
  rcases degree_zero_one ad (coneImage M F d) with v|v
  · exact v.mono fun r => (union_iff hf _ r).mpr
  obtain ⟨a,l⟩ := test_for_null ad _ v
  obtain ⟨y,rfl⟩ := (IU882.deg_spec _).mp hd
  let b := join c (join a y)
  obtain ⟨r,e,t⟩ := p b (join_l _ _)
  have m := (member_degree (hf.2 _ ((IU882.deg_spec _).mpr ⟨b,rfl⟩)) r).mp e
  have z := on_cone hf y b ((join_r _ _).trans (join_r _ _))
  exact (l b ((join_l _ _).trans (join_r _ _)) r (m.symm ▸ z) t).elim

end IU8113
