import ExtensionBorel1636

/-! §16.3.6, interpreted forcing and decoder assertions. This head
does not assert the algebraic or cycle transfer. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonGround IU1632 IU1633 IU1633.Names Steps

structure Interpreted {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    (W : Name A) : Prop where
  laws : ZFC U
  semantics : ∀ {n} (f : SetFormula n) (x : Fin n → Name A),
    sat U f (obj U ∘ x) ↔ U.holds (f.eval x)
  indices : NaturalOrder U
  ordinals : Alephs U
  powers : Arithmetic U
  regulars : ∀ κ : Cardinal.{0}, κ.IsRegular → Regular (card U κ)
  sequences : ∃ E, FunctionSet E (omega U) (card U lam) ∧ Equip (card U lam) E
  table : ∃ D, UniversalAt (card U lam) D
  ladders : Guessing U
  decoder : ∃ D w, UniversalSquare U D ∧ BitTests D (obj U (opens w)) ∧
    ∀ x y, Edge D (opair (R U x) (R U y)) (R U (readRows (test W) (two x y)))
  binary : ∃ B : Obj U, BinaryTest B ∧ SquareBorel B
  kunen : ∀ K J, Inj J K (reals U) → Kunen K

theorem interpret {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) : Interpreted U W := by
  obtain ⟨a,s⟩ := projection h U
  have bb := borel_decoder U s
  obtain ⟨D,_,hd,_⟩ := s
  exact ⟨zfc U,truth U,natural_order U,alephs U a,a,
    fun _ hr => regular U hr a (h.preserves.2 _),exponent U a,
    change_square U (Y := reals U) (D := D) hd a.2.1,guessing U h.model.ladders,
    fsigma_graph U h.model.test.2.2.2.1 h.model.reals,bb,all_kunen U h.model⟩

theorem successive_extension (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Mixed.Calculation L F e W ∧ Integral.Short (PosetRO (Pair F e)) ∧ Integral.Realized W ∧
        Nonempty (Ultra (PosetRO (Pair F e))) ∧
        ∀ U : Ultra (PosetRO (Pair F e)), Interpreted U W := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr⟩ := Integral.successive_integral gch
  let _ := h.nontrivial
  obtain ⟨U,_⟩ := Ultra.through (bot_lt_top : (⊥ : PosetRO (Pair F e)) < ⊤)
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,⟨U⟩,interpret h⟩
end IU.Model1636.Extension
