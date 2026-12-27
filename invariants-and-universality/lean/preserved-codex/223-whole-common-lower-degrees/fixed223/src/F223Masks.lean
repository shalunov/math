import F223Search
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

def target (b : Real M) (j : N M) := bit b (cp (ev j) 0)
def Flat (b : Real M) := ∀ j, bit b j = bit b (cp (lo j) 0)

theorem flatD {r : Γ → Real M} (e : RV A r) : D A (fun a => Flat (r a)) := by
  unfold Flat
  apply D.allN
  let j := Num.norm (V.last A)
  exact (bitD e.up j).eq (bitD e.up (j.lo.cp (Num.const _)))

theorem flat_payload (x : Real M) : Flat (payload x) :=
  by
    intro j
    have q := (join_le (TLe.refl x) (tag_le 0 x)).ap Computes.ident.left
    rw [payload,q.1.bit_tape,q.1.bit_tape,lo_cp]

theorem leading (b r : Real M) : bx (bit r 0) (bit (addBits r b) 0) = target b 0 := by
  rw [target,ev0,cp,p0,p0,t0,←add_xor,bxc (bit r _) _,bxc (bit r _) _,bxlaw,bit_bool]

def Advance (ρ : Fn M) := ∀ j, ρ (ev j) = ev (S j)

/-- The actual signed permutations have a computable inverse and advance
the nonnegative rows. The same row map is used across generators. -/
def Shifts (x : Real M) (m : N M) (σ : N M → Real M → Real M) :=
  ∃ ρ, Inside ρ ∧ Advance ρ ∧ ∀ a, a < m → ∃ f g b, Computes (bit x) f ∧ Computes (bit x) g ∧
    (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) ∧ TLe b x ∧ (∀ i, lo (f i) = ρ (lo i)) ∧
    ∀ r, σ a r = Action f b r

theorem symmetries (h : Shifts x m σ) : Symmetries x m σ := by
  obtain ⟨_,_,_,h⟩ := h
  intro a ha
  obtain ⟨f,g,b,c,d,l,k,t,_,r⟩ := h a ha
  exact ⟨f,g,b,c,d,l,k,t,r⟩

theorem transport_mask (h : Shifts x m σ) (fl : Flat b₀) :
    ∃ b, Flat b ∧ (∀ j, target b j = target b₀ (S j)) ∧
      ∀ a, a < m → ∀ r, σ a (addBits r b₀) = addBits (σ a r) b := by
  obtain ⟨ρ,d,t,u⟩ := h
  let g := fun i => cp (ρ (lo i)) 0
  have dg : Inside g := graph_exists
    (((FnV.fixed d).call (Num.norm (V.root M)).lo).cp (Num.const _))
  refine ⟨Reindex g b₀,?_,?_,?_⟩
  · intro i; rw [reindex_bit dg,reindex_bit dg]; simp only [g,lo_cp]
  · intro j; rw [target,target,reindex_bit dg]; simp only [g,lo_cp,t j]
  intro a l r
  obtain ⟨f,_,z,c,_,_,_,_,v,e⟩ := u a l
  rw [e,e,Action,Action]
  apply Real.by_bit
  intro j
  have y : bit b₀ (f j) = bit b₀ (g j) := by rw [fl (f j),v]
  simp only [add_bit,reindex_bit c.1,reindex_bit dg,← y]
  rcases bit_cases r (f j) with p|p <;> rcases bit_cases b₀ (f j) with u|u <;>
    rcases bit_cases z j with g|g <;> simp [p,u,g,nz,Ne.symm nz]

/-- Specializing the exact dispatch theorem at the sole label recovers
both the child tag and the finite checks used by the recursive search. -/
theorem genuine (g : Verified x E₀ G 1 m σ τ B r₀) (l : a₀ < m) :
    StepAt B a₀ (rep G r₀ 0) (τ 0 r₀) (rep G (σ a₀ r₀) 0) (τ 0 (σ a₀ r₀)) := by
  obtain ⟨_,j,_,_,h,t⟩ := (g.2 _ (next _)).2 _ l
  have eq := (ltS.mp j).resolve_right (lt0 _)
  rw [eq] at h t
  refine ⟨h,?_⟩
  simpa only [Query,lo_cp,hi_cp] using t

def Answer (G : M.obj) (τ : N M → Real M → N M) (B m Q : N M)
    (b r : Real M) (n : N M) :=
  ExactBit B m Q (rep G r 0) (τ 0 r) (rep G (addBits r b) 0) (τ 0 (addBits r b))
    n (target b n)

def Error (G : M.obj) (τ : N M → Real M → N M) (B m Q : N M)
    (b : Real M) (n : N M) (r : Real M) :=
  ¬∀ i, i < n → Answer G τ B m Q b r i

theorem errorD {r b : Γ → Real M} {i : Γ → N M} (G : M.obj)
    (t : Indices M τ) (B m Q : N M) (hb : RV A b) (hn : Num A i) (hr : RV A r) :
    D A (fun a => Error G τ B m Q (b a) (i a) (r a)) := by
  unfold Error Answer target ev
  apply D.neg; apply D.allN
  let j := Num.norm (V.last A)
  let s := addD hr hb
  exact (j.lt hn.up).imp
    (exactD B m Q (repD G hr.up (Num.const _)) (t (Num.const _) hr.up)
      (repD G s.up (Num.const _)) (t (Num.const _) s.up)
        j (bitD hb.up ((j.add j).cp (Num.const _))))

end IU223FO.Fixed
