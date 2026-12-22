module
public import StrictDefectEnlargement16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {k:ℕ}
def leftPick (η:(Fin k⊕Fin m) ≃ Fin n):Fin k↪Fin n:=Function.Embedding.inl.trans η.toEmbedding
def rightPick (η:(Fin k⊕Fin m) ≃ Fin n):Fin m↪Fin n:=Function.Embedding.inr.trans η.toEmbedding
theorem right_comp (η:(Fin k⊕Fin m) ≃ Fin n):range (rightPick η)=(range (leftPick η))ᶜ:=by
  ext i;obtain ⟨v,rfl⟩:=η.surjective i;cases v with
  | inl j=>
    constructor
    · rintro ⟨t,h⟩;exact (Sum.inr_ne_inl (η.injective h)).elim
    · intro h;exact (h ⟨j,rfl⟩).elim
  | inr j=>
    constructor
    · rintro _ ⟨t,h⟩;exact Sum.inl_ne_inr (η.injective h)
    · intro _;exact ⟨j,rfl⟩
theorem selector_split (η:(Fin k⊕Fin m) ≃ Fin n):
    (selectRows (leftPick η))ᵀ*(selectRows (leftPick η))+(selectRows (rightPick η))ᵀ*(selectRows (rightPick η))=1:=by
  ext i j
  let f (a:Fin n):ℤ:=(1:Rows n n) a i*(1:Rows n n) a j
  have full: (∑a:Fin k⊕Fin m,f (η a))=∑a:Fin n,f a:=η.sum_comp _
  rw [Fintype.sum_sum_type] at full
  change (∑l:Fin k,f (η (.inl l)))+(∑l:Fin m,f (η (.inr l)))=_
  rw [full];simp [f,Matrix.one_apply,eq_comm]
theorem select_comp (b:Fin r↪Fin k)(s:Fin k↪Fin n):
    (selectRows b)*(selectRows s)=selectRows (b.trans s):=by
  ext i j;change (∑l,(1:Rows k k) (b i) l*(selectRows s) l j)=(selectRows s) (b i) j
  simp [Matrix.one_apply]
theorem select_mul (s:Fin k↪Fin n)(U:Rows n n)(i:Fin k):(selectRows s*U) i=U (s i):=by
  funext j;change (∑l,(1:Rows n n) (s i) l*U l j)=U (s i) j;simp [Matrix.one_apply]

theorem in_split (U H:Rows n n)(l:H*U=1)(η:(Fin k⊕Fin m) ≃ Fin n):
    (H*(selectRows (leftPick η))ᵀ)*(selectRows (leftPick η)*U)+
      (H*(selectRows (rightPick η))ᵀ)*(selectRows (rightPick η)*U)=1:=by
  calc
    _ = H * (((selectRows (leftPick η))ᵀ*selectRows (leftPick η)+(selectRows (rightPick η))ᵀ*selectRows (rightPick η))*U) := by simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    _ = 1 := by rw [selector_split,Matrix.one_mul,l]
theorem split_counts (η:(Fin k⊕Fin m) ≃ Fin n):k+m=n:=by simpa using Fintype.card_congr η
theorem sat_independent (C:Rows r n)(cs:Sat C):Indep C:=by
  obtain ⟨Z,hz⟩:=cs
  intro y;exact ⟨addMap Z y,(add_comp C Z y).symm.trans (hz ▸ add_one y)⟩
theorem row_inherit (s:Fin r↪Fin n)(U H:Rows n n)(rt:U*H=1):Indep (selectRows s*U):=by
  apply sat_independent;refine ⟨H*(selectRows s)ᵀ,?_⟩
  rw [Matrix.mul_assoc,←Matrix.mul_assoc U,rt,Matrix.one_mul]
  ext i j;change (∑l,(1:Rows n n) (s i) l*(1:Rows n n) (s j) l)=(1:Rows r r) i j
  simp [Matrix.one_apply,s.injective.eq_iff,eq_comm]

def emptySlot (n:ℕ):Fin 0↪Fin n:=⟨Fin.elim0,fun i=>i.elim0⟩
theorem empty_slot (n:ℕ):range (emptySlot n)=∅:=by ext i;constructor <;> rintro ⟨t,_⟩ <;> exact t.elim0
end EAC.ResultI.Weighted15.Block16
end
