import IU881Transport
/-! The graph for a list injection acts on bits of whole rows. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

variable {I J a b σ : M.obj}

theorem index_nat (h : lists M I a) : M.sub I M.omega := by
  rcases h.1 with e|e
  · rw [e]; exact fun _ q => q
  · exact Slots.nat_sub ⟨_,e⟩

theorem norm_index (h : lists M I a) (e : M.mem t I) : (asN M t).v = t :=
  congrArg N.v (asN_v (⟨_,index_nat h _ e⟩ : N M))

def rowEdges (M : Model.{u}) (J σ : M.obj) :=
  cut M (cross M M.omega M.omega) fun t =>
    ∃ (j : M.obj) (k : N M), M.mem j J ∧
      t = M.ordered (cp (asN M (read M σ j)) k).v (cp (asN M j) k).v

theorem row_edge (J σ : M.obj) (i l : N M) :
    edge (rowEdges M J σ) i l ↔
    ∃ (j : M.obj) (k : N M), M.mem j J ∧
      i = cp (asN M (read M σ j)) k ∧ l = cp (asN M j) k := by
  unfold edge rowEdges
  rw [mem_cut _ (by sets881),and_iff_right (in_cross i.ok l.ok)]
  constructor
  · rintro ⟨j,k,h,e⟩
    obtain ⟨u,v⟩ := op_inj (M:=M) e
    exact ⟨j,k,h,N.ext u,N.ext v⟩
  · rintro ⟨j,k,h,rfl,rfl⟩
    exact ⟨j,k,h,rfl⟩

theorem row_partial (ia : lists M I a) (jb : lists M J b) (g : Maps M J I σ)
    (inj : ∀ j k, M.mem j J → M.mem k J → read M σ j = read M σ k → j = k) :
    partialBij M (rowEdges M J σ) := by
  constructor
  · intro i j l h q
    obtain ⟨t,k,a₁,rfl,rfl⟩ := (row_edge _ _ _ _).mp h
    obtain ⟨w,m,b₁,e,rfl⟩ := (row_edge _ _ _ _).mp q
    obtain ⟨u,rfl⟩ := cp_inj e
    have eq := congrArg N.v u
    rw [norm_index ia (g.2 _ a₁),norm_index ia (g.2 _ b₁)] at eq
    rw [inj _ _ a₁ b₁ eq]
  · intro i j l h q
    obtain ⟨t,k,a₁,rfl,rfl⟩ := (row_edge _ _ _ _).mp h
    obtain ⟨w,m,b₁,rfl,e⟩ := (row_edge _ _ _ _).mp q
    obtain ⟨u,rfl⟩ := cp_inj e
    have eq := congrArg N.v u
    rw [norm_index jb a₁,norm_index jb b₁] at eq
    rw [eq]

theorem row_related {x y : Real M} (h : related (rowEdges M J σ) x y)
    (j : M.obj) (a : M.mem j J) :
    row M x (asN M (read M σ j)) = row M y (asN M j) := by
  apply Real.by_mem; intro k
  rw [row_spec,row_spec]
  exact h _ _ ((row_edge _ _ _ _).mpr ⟨j,k,a,rfl,rfl⟩)
end IU881.Shift
