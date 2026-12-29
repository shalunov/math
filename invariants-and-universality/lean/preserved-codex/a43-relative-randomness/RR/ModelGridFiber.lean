import RR.ModelGridQuickTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

open Listing.Lottery
variable {π : Fn M}

def Uniform (π : Fn M) (n m k : N M) :=
  Inside π ∧ (∀ j, j < m → π j < n) ∧
    ∀ i, i < n → Card (fun j => j < m ∧ π j = i) (pow k)

theorem sum_pullback (u : Uniform π n m t) (a : Inside f) (b : Inside g)
    (p : ∀ j, j < m → g j = f (π j)) :
    accum g m = stretch (accum f n) t := by
  let F := fun i j => j < m ∧ π j = i
  let L := fun i => pile (f i) (fun _ => F i)
  have d : SeqDef M F := fun i j => (j.lt (Num.const _)).and (((FnV.fixed u.1).call j).eq i)
  have e : SeqDef M L := by
    intro Γ A i j v w
    apply D.exN
    apply D.exN
    let l := (Num.norm (V.last A)).up
    let y := Num.norm (V.last A.up)
    exact (l.lt ((FnV.fixed a).call v).up.up).and ((d v.up.up y).and (w.up.up.eq (l.cp y)))
  have v : Card (pile n L) (accum (fun i => stretch (f i) t) n) := by
    apply pile_card e (Radius.shift_inside a t)
    intro i h
    rw [← times_pow]
    exact copies_card (d.row i) (u.2.2 _ h) (f i)
  rw [accumulated a] at v
  let H := fun i l => l < g i
  have r : Card (pile m H) (accum g m) :=
    pile_card (fun i l => l.lt ((FnV.fixed b).call i)) b (fun _ _ => segment_card _)
  apply r.eq
  let z := Num.norm (V.root M)
  apply v.map (f:=fun x => cp (hi (hi x)) (lo (hi x))) (graph_exists (z.hi.hi.cp z.hi.lo))
  · rintro _ _ ⟨i,_,_,⟨l,j,_,⟨_,h⟩,rfl⟩,rfl⟩ ⟨i',_,_,⟨l',j',_,⟨_,h'⟩,rfl⟩,rfl⟩ q
    simp only [lo_cp,hi_cp] at q
    obtain ⟨rfl,rfl⟩ := cp_inj q
    rw [← h,← h']
  intro x
  constructor
  · rintro ⟨j,l,q,y,rfl⟩
    change l < g j at y
    rw [p _ q] at y
    exact ⟨cp (π j) (cp l j),⟨_,_,u.2.1 _ q,⟨_,_,y,⟨q,rfl⟩,rfl⟩,rfl⟩,
      by simp only [lo_cp,hi_cp]⟩
  rintro ⟨_,⟨i,_,_,⟨l,j,y,⟨q,h⟩,rfl⟩,rfl⟩,rfl⟩
  exact ⟨j,l,q,by unfold H; rwa [p _ q,h],by simp only [lo_cp,hi_cp]⟩

end RR.Internal.Cubical
