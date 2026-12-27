import IU881Compact
/-! Specialize the tail argument to degree output and expose the
one-input alternative. -/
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

variable {x y : Real M}

theorem tail_le (n : N M) (h : ∀ i, n ≤ i → bit x i = bit y i) : TLe x y := by
  open Computes in
    apply (ident.iflt (kon n) ((kon (tab n (bit x))).look ident)
      (Computes.self (bitIn y))).cong
    intro i
    split
    next a => exact look_tab (bitIn _) a
    next a => exact (h i ((split_lt _ _).resolve_left a)).symm

theorem vector_tail (I a : M.obj) (n : N M) (h : ∀ i, n ≤ i → bit x i = bit y i) :
    vector M I a x = vector M I a y := by
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j hj
  have v (i) (hi : n ≤ i) :
      bit (row M x (asN M j)) i = bit (row M y (asN M j)) i := by
    have t := h (cp (asN M j) i) (ll hi (cpR _ _))
    unfold bit at *
    rw [row_spec,row_spec]; exact t
  rw [vector_get _ _ hj,vector_get _ _ hj]
  exact (degree_eq _ _).mpr
    ⟨join_le (join_l _ _) ((tail_le n v).trans (join_r _ _)),
      join_le (join_l _ _) ((tail_le n (fun i hi => (v i hi).symm)).trans (join_r _ _))⟩

theorem outputD (I a H : M.obj) (v : RV A r) :
    V A fun t => value M I a H (r t) := (V.const H).rd (vectorV I a v)

def computesRow (M : Model.{u}) (I a H i : M.obj) (x : Real M) :=
  below M (read M (vector M I a x) i) (value M I a H x)

def uncomputed (M : Model.{u}) (I a H : M.obj) :=
  ∀ i, M.mem i I → ¬ Fair M (computesRow M I a H i)

def varies (M : Model.{u}) (I a H : M.obj) :=
  ∀ t, ¬ Fair M (fun x => value M I a H x = t)

theorem noncapture (ad : AD M) (h : uncomputed M I a H) (v : M.mem t I) :
    Fair M (fun z => ¬ computesRow M I a H t z) := by
  apply (decide_tail ad (p:=computesRow M I a H t) ?_ ?_).resolve_left (h _ v)
  · exact fun e => belowD ((vectorV _ _ e).rd (V.const _)) (outputD _ _ _ e)
  · intro x y n u; unfold computesRow value; rw [vector_tail I a n u]; exact id

theorem simultaneous_noncapture (ad : AD M) (ha : lists M I a) (h : uncomputed M I a H) :
    Fair M (fun z => ∀ i, M.mem i I → ¬ computesRow M I a H i z) :=
  fair_every_row ad ha (q:=fun i z => ¬ computesRow M I a H i z)
    (fun u e => (belowD ((vectorV _ _ e).rd u) (outputD _ _ _ e)).neg)
    (fun _ e => noncapture ad h e)

def failsSlice (M : Model.{u}) :=
  ∃ (b : Real M) (K : M.obj), Maps M (degrees M) (degrees M) K ∧
    (∀ t, ¬ Fair M (fun y => read M K (degree (join b y)) = t)) ∧
    Fair M (fun y => ¬ below M (degree (join b y)) (read M K (degree (join b y))))

def masked (I a H : M.obj) (n : N M) :=
  Fair M (fun x => ∃ t, Fair M fun y => rowOutput I a H n x y = t)

theorem single_position (ad : AD M) (ha : lists M I a)
    (hh : Maps M (vectors M I) (degrees M) H)
    (v : uncomputed M I a H) (hi : M.mem n.v I) :
    failsSlice M ∨ masked I a H n := by
  have h := row_sections ad ha hi H (p:=fun d t => ¬ below M d t)
    (fun u w => (belowD u w).neg) (noncapture ad v hi)
  by_cases e : failsSlice M
  · exact .inl e
  right
  apply h.mono; intro x hx
  apply Classical.byContradiction; intro no
  exact e ⟨parameter M a n.v,_,section_mem hh (vector_in I a x) n.v,
    fun t ht => no ⟨t,ht⟩,hx⟩

theorem rigidity_single (ad : AD M) (h : ¬ rigidity M I a) : failsSlice M := by
  obtain ⟨K,G,x,hK,_,c,v⟩ := vertical_rigidity_conflict ad h
  exact ⟨x,K,hK,v,c.mono fun _ t => t.1⟩

end IU881.Freeze
