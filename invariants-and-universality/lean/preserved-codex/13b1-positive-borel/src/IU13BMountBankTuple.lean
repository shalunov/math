import IU13BMountBankNumeral
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

def Tuple (M : ZFCModel.{0}) (Z f n : M.obj) :=
  (∀ p, M.mem p Z → M.mem p f →
    ∃ i, M.mem i Z ∧ M.mem i n ∧ ∃ a, M.mem a Z ∧ OrderedIn M Z p i a) ∧
  (∀ i, M.mem i Z → M.mem i n → ∃ a, M.mem a Z ∧ graphIn M Z f i a) ∧ functionalIn M Z f

theorem tuple_adm (M : ZFCModel.{0}) :
    Adm M (fun Z v => Tuple M Z (v 0) (v 2)) := by
  have g := ordered_test M 1 3 4 (by decide) (by decide) (by decide)
  have f := graphIn_adm M 0 3 4 (by decide) (by decide) (by decide)
  have a := ((member M 1 0).imp (((member M 3 2).and (g.some 4)).some 3)).all 1
  have b := ((member M 3 2).imp (f.some 4)).all 3
  exact a.and (b.and (functionalIn_adm M))

theorem tuple_iff (t : M.isTrans X) (fx : M.mem f X) (nx : M.mem n X) :
    Tuple M X f n ↔ M.Map f n X := by
  constructor
  · rintro ⟨range,total,func⟩
    have r : M.Rel n X f (M.atPair f) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro p pf
      have px := t _ fx _ pf
      obtain ⟨i,ix,in',a,ax,eq⟩ := range _ px pf
      exact ⟨i,a,in',ax,(ordered_in_iff t px ix ax).mp eq⟩
    refine (r.map (fun i hi => ?_)).1
    have ix := t _ nx _ hi
    obtain ⟨a,ax,ia⟩ := total _ ix hi
    exact ⟨a,ax,(graphIn_iff t fx ix ax).mp ia,fun _ bx ib =>
      func _ ix _ bx _ ax ((graphIn_iff t fx ix bx).mpr ib) ia⟩
  intro f'
  refine ⟨?_,?_,?_⟩
  · intro p px pf
    obtain ⟨i,in',rfl⟩ := f'.1 _ pf
    have ix := t _ nx _ in'
    have ax := (f'.2 _ in').1
    exact ⟨_,ix,in',_,ax,(ordered_in_iff t px ix ax).mpr rfl⟩
  · intro i ix hi
    have a := f'.2 _ hi
    exact ⟨_,a.1,(graphIn_iff t fx ix a.1).mpr a.2⟩
  intro i ix a ax b bx ha hb
  exact (map_at f' ((graphIn_iff t fx ix ax).mp ha)).symm.trans
    (map_at f' ((graphIn_iff t fx ix bx).mp hb))

end Bank
end IU13B1.Neeman
