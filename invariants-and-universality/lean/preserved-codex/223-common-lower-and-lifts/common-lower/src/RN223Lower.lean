import RN223Erase
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}

theorem reverse_sections (sec : Sections M) (c : CountableIn M I)
    (sub : M.sub J I) (h : Complement M I J U)
    (P : M.obj → M.obj → Prop)
    (d : D (base M) (fun r => P (restrict M J r) (restrict M U r)))
    (p : Typical M J (fun r => Typical M U (P r))) :
    Typical M U (fun t => Typical M J (fun r => P r t)) := by
  have k : M.sub U I := fun z hz => ((h z).mp hz).1
  have q := swap_part sub h
  have a := (section_iff sec c sub h (P:=fun r => P (restrict M J r) (restrict M U r)) d).mpr
    (p.imp fun r hr y => y.imp fun t ht b => by
      rw [(split_inverse sub h hr ht).1,(split_inverse sub h hr ht).2]
      exact b)
  apply ((section_iff sec c k q (P:=fun r => P (restrict M J r) (restrict M U r)) d).mp a).imp
  intro t ht u
  apply u.imp
  intro r hr v
  rwa [(split_inverse k q ht hr).1,(split_inverse k q ht hr).2] at v

def Known (M : Model.{u}) (I a Y : M.obj) (x : Real M) :=
  Positive M I (fun t => Cone M x (Output M I a Y t))

def Fresh (M : Model.{u}) (I a Y i r : M.obj) := ¬ Known M I a Y (X M a r i)

/-- A random translated input almost surely misses the entire positive
lower set. Reverse the two sections before identifying the fresh row. -/
theorem avoids (sec : Sections M) (c : CountableIn M I)
    (y : OneOutput M I Y) (hi : M.mem i I) (a : M.obj) :
    Typical M I (Fresh M I a Y i) := by
  let P := fun r t => ¬ Cone M (join (row M a i) (row M t I)) (Output M I a Y r)
  have u : Typical M I (fun r => Typical M (single M I) (P r)) := by
    apply typical_all
    intro r _
    have z := single_degree (y _ (draw_degrees M I a r))
    apply (frozen_diffuse (I:=single M I) (i:=I) (single_mem.mpr rfl)
      (row M a i) (single_fin _ _) z).subset
    intro t _ n
    obtain ⟨x,e,q⟩ := byContradiction n
    exact ⟨x,single_mem.mpr e,q⟩
  have q := reverse_sections sec (ext_countable c) (extends_rows M I) (comp_ext M I) P
    (by unfold P Output row; rn223) u
  let s := fun r => rowsOf M (single M I) (fun _ => row M r i)
  have z (r) : RV (base M) (fun _ => row M r i) := by unfold row; fu
  have t : Typical M I (fun r => Typical M I (fun v => P v (s r))) := by
    have d : V (base M) (fun _ => i) := V.const _
    refine transport_null q (fun _ => i) s (fun r _ => rows_rowsOf (z r))
      (array M (single M I) (fun _ => i)) (fun _ hj => array_read (array_spec d) hj)
      (fun _ _ => hi) (fun _ _ hj hk _ => (single_mem.mp hj).trans (single_mem.mp hk).symm)
      (fun r _ hj => row_rowsOf (z r) hj)
  apply t.imp
  intro r _ b h
  apply pos_iff.mp h
  apply b.imp
  intro v _ w
  unfold P s at w
  rw [row_rowsOf (z r) (single_mem.mpr rfl)] at w
  exact w

theorem may_empty {x : Real M} (h : May M I M.empty a Y r x) :
    Known M I a Y x := by
  have e : diff M I M.empty = I := M.ext _ _ fun z => by
    rw [diff_spec,and_iff_left (fun t => M.empty_spec _ t)]
  unfold May at h
  rw [e] at h
  apply posImp h
  intro t ht p
  have eq : splice M I M.empty r t = t := by
    apply rows_eq (spliced _ _ _ _ _) ht
    intro z hz
    rw [splice_at hz,ite_eq_right (M.empty_spec _)]
  rwa [eq] at p

/-- Internal finite descent. Even an externally nonstandard finite head
is exhausted by the model induction scheme. -/
theorem eliminate {x : Real M} (f : Head M I F)
    (b : May M I F a Y r x)
    (del : ∀ G, Head M I G → ∀ i, M.mem i G →
      May M I G a Y r x → May M I (erase M G i) a Y r x) :
    Known M I a Y x := by
  obtain ⟨n,t,e⟩ := f.2
  let P (k : N M) := ∃ G, Head M I G ∧ M.sub G F ∧ May M I G a Y r x ∧
    ∀ j, j < k → ¬ M.mem (read M t j.v) G
  have code : D (base M) (fun z => P (asN M z)) := by
    unfold P Sets.sub
    rn223
  have first : P 0 := ⟨F,f,fun _ p => p,b,fun _ l => (lt0 _ l).elim⟩
  have step (k : N M) (h : P k) : P (S k) := by
    obtain ⟨G,g,v,m,w⟩ := h
    let i := read M t k.v
    by_cases hi : M.mem i G
    · refine ⟨erase M G i,head_erase g i,fun z hz => v _ ((erase_spec _ _ _ _).mp hz).1,
        del G g i hi m,?_⟩
      intro j hj p
      obtain ⟨u,q⟩ := (erase_spec _ _ _ _).mp p
      rcases ltS.mp hj with rfl|l
      · exact q rfl
      · exact w j l u
    · exact ⟨G,g,v,m,fun j hj => by rcases ltS.mp hj with rfl|l; exact hi; exact w j l⟩
  obtain ⟨G,_,u,v,p⟩ := D.ind (r:=P) code first step n
  have z : G = M.empty := by
    apply M.ext
    intro i
    refine ⟨fun hi => ?_,fun t => (M.empty_spec _ t).elim⟩
    obtain ⟨j,hj,rfl⟩ := (e _).mp (u i hi)
    exact (p _ hj hi).elim
  rw [z] at v
  exact may_empty v

end IU223FO
