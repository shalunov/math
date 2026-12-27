import IU881Compiler
/-! Synchronize an arbitrary successful execution with one relative
reader on all the successful random inputs of that code. -/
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


theorem compile_row (a : executed p P n y F) (h : k < n) : readerAt p P n k := by
  apply D.ind (r:=fun m => m ≤ n → ∀ j, j < m → readerAt p P n j) _ _ _ n (refl _) k h
  · have i := Num.norm (V.root M)
    apply D.imp (i.le (Num.const n)); apply D.allN
    have j := Num.norm (V.last (base M))
    exact (j.lt i.up).imp (readerD p P n j)
  · exact fun _ j u => (lt0 j u).elim
  intro j ih u i e
  have v := Sle.mp u
  specialize ih (le_of_lt v)
  rcases ltS.mp e with rfl|l
  · exact reader_step a v ih
  exact ih _ l

theorem reader_code (h : RunsAt M (join p y) k c) :
    ∃ G, Computes (bit p) G ∧ ∀ x, RunsAt M (join p x) k c → tracks x G (bit c) := by
  obtain ⟨n,j,P,F,rfl,v,d,_⟩ := h
  obtain ⟨R,g,t⟩ := compile_row (p:=p) (P:=P) (y:=y) (F:=F) d v
  refine ⟨_,g,fun x u => ?_⟩
  obtain ⟨m,l,Q,B,e,_,w,r⟩ := u
  obtain ⟨rfl,z⟩ := cp_inj e
  obtain ⟨rfl,_⟩ := cp_inj z
  rw [r]
  apply t
  intro i hi
  rw [← look_tab (fnVal M P) hi,z,look_tab (fnVal M Q) hi]
  exact w _ hi

def soundPiece (U : Real M) (G : Fn M) (c : Real M) :=
  ∀ x, ¬ OpenAt U 0 x → tracks x G (bit c)

theorem program_piece (ad : AD M) (h : fixedProgram M) :
    ∃ (p c U : Real M) (G : Fn M), ¬ TLe c p ∧ Computes (bit p) G ∧
      ¬ Fair M (OpenAt U 0) ∧ soundPiece U G c := by
  obtain ⟨p,c,k,b,v⟩ := h
  obtain ⟨U,d,g⟩ := compact_positive ad (p:=fun x => RunsAt M (join p x) k c)
    (fun u => runsAtD (joinV (RV.const _) u) (Num.const _) (RV.const _)) v
  obtain ⟨x,e⟩ : ∃ x, ¬OpenAt U 0 x := Classical.byContradiction fun no =>
    d ((fair_true M).mono fun x _ => Classical.byContradiction fun ne => no ⟨x,ne⟩)
  obtain ⟨G,r,t⟩ := reader_code (g x e)
  exact ⟨p,c,U,G,b,r,d,fun x a => t _ (g _ a)⟩

end IU881.Freeze
