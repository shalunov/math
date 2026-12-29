import RR.ModelTest
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

theorem tabulate {F : N M → N M → Prop} (d : SeqDef M F) (n : N M) :
    (∀ j, j < n → ∃ w, F j w) ↔ ∃ t, ∀ j, j < n → F j (look t j) := by
  constructor
  · intro q
    let f := fun j => minim (F j)
    have u : Inside f := graph_exists (minD (P:=fun x => F (asN M x))
      (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
    refine ⟨tab n f,fun j z => ?_⟩
    rw [look_tab u z]
    exact (min_spec (SeqDef.row d j) (q j z)).1
  exact fun ⟨t,g⟩ j z => ⟨_,g j z⟩

def slot (q j : N M) := cp (cp (lo q) j) (look (hi q) j)

theorem Test.every {F : N M → N M → Real M → Prop}
    (p : Test (fun i => F (lo i) (hi i))) (v : Computes (Null M) a) :
    Test (fun i x => ∀ j, j < a i → F i j x) := by
  obtain ⟨d,g⟩ := p
  let L := fun q j => d.live (slot q j)
  let T := fun q j => d.need (slot q j)
  have l : Check (Null M) (fun q => ∀ j, j < a (lo q) → L q j) :=
    checkEvery (T:=L) (d.test.pre
      ((ident.left.left.pair ident.right).pair (ident.left.right.look ident.right))) (v.ap ident.left)
  have s : Computes (Null M) (fun q => consAll (T q) (a (lo q))) := by
    apply loop (s:=fun q j z => cat z (T q j)) (v.ap ident.left) (kon (cp 0 0))
    exact catPC ident.right.right (d.asks.ap ((ident.left.left.pair ident.right.left).pair
      (ident.left.right.look ident.right.left)))
  refine ⟨⟨_,_,l,s⟩,fun i x => ?_⟩
  have h (j) : F i j x ↔ Hits d x (cp i j) := by simpa only [lo_cp,hi_cp] using g (cp i j) x
  have w : SeqDef M (fun j z => Fires d x (cp i j) z) :=
    fun j z => firesD d (RV.const _) ((Num.const i).cp j) z
  have e (q : N M) : Inside (T q) := by
    let z := Num.norm (V.root M)
    exact graph_exists ((FnV.fixed d.asks.1).call (((Num.const _).cp z).cp ((Num.const _).look z)))
  simp only [h,Hits]
  rw [tabulate w]
  apply exists_congr
  intro z
  change _ ↔ (∀ j, j < a (lo (cp i z)) → L (cp i z) j) ∧
    Shows (consAll (T (cp i z)) (a (lo (cp i z)))) x
  rw [all_shows (e _)]
  simp only [Fires,L,T,slot,lo_cp,hi_cp]
  exact ⟨fun t => ⟨fun j b => (t j b).1,fun j b => (t j b).2⟩,
    fun t j b => ⟨t.1 j b,t.2 j b⟩⟩

theorem Test.unless {U : N M → Prop} (h : Check (Null M) U) (p : Test P) :
    Test (fun i x => U i → P i x) := by
  apply (Test.every (F:=fun i _ => P i) (p.pre ident.left) (h.choose (kon 1) (kon 0))).congr
  intro i x
  by_cases s : U i
  · rw [ite_eq_left s]
    exact ⟨fun t _ => t 0 (next _),fun t _ _ => t s⟩
  rw [ite_eq_right s]
  exact ⟨fun _ t => (s t).elim,fun _ j t => (lt0 j t).elim⟩

end Listing
end RR.Internal
