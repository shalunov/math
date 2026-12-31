import Directed.Realization
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
/-- The image law rules out computation of every fixed tape above P.
The cone may depend on that tape. -/
def ComputesFixed (J : Real M → M.obj) (X Y : Real M) :=
  ∃ Z, J Y = degree Z ∧ TLe X Z

theorem computesFixedD (g : DegreeMap J) : BiRegion M (ComputesFixed J) := by
  intro Γ A x y u v
  apply D.exR
  let z := RV.view (V.last A)
  exact ((g.1.graph v.up).eq (V.degree z)).and (D.TLe u.up z)

theorem avoids_fixed (ad : AD M) (g : DegreeMap J) (t : translated J P) (e : ¬TLe X P) :
    OnCone (fun Y => ¬ComputesFixed J X Y) := by
  apply negativeCone ad (computesFixedD g)
  · rintro _ a b p ⟨Z,q,r⟩
    exact ⟨Z,(g.2.2 _ _ p).symm.trans q,r⟩
  rintro ⟨b,v⟩
  obtain ⟨R,⟨Y,p,w⟩,m⟩ := ((t b).both (fresh_le ad X P)).exists_mem
  obtain ⟨Z,i,j⟩ := v Y p
  exact e (m.mp (j.trans ((degree_eq _ _).mp (i.symm.trans w)).1))

theorem avoids_inputs (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (fun Y => ∀ Z, J Y = degree Z → ¬TLe Y Z) := by
  obtain ⟨X,e⟩ := (random_ae P).exists_mem
  obtain ⟨b,v⟩ := avoids_fixed ad g t (random_not_le e)
  exact ⟨join b X,fun Y p Z l h => v Y ((join_l _ _).trans p) ⟨Z,l,((join_r _ _).trans p).trans h⟩⟩

theorem stableD (g : DegreeMap J) : Region M (StableLabel J) := by
  intro Γ A x v
  apply aeD
  let u := v.up.up.up
  exact (g.1.graph (u.join (RV.view (V.last _)))).eq (g.1.graph u)

theorem stable_transport (g : DegreeMap J) (e : degree X = degree Y) (s : StableLabel J X) :
    StableLabel J Y :=
  s.mono fun Z p => (g.2.2 _ _ (congr_join e Z)).symm.trans (p.trans (g.2.2 _ _ e))

def Atom (J : Real M → M.obj) (X : Real M) (d : M.obj) :=
  Positive (fun Y => J (join X Y) = d)

variable {D₀ : M.obj}

theorem full_atom (ad : AD M) (g : DegreeMap J) (e : Atom J X D₀) :
    AE (fun Y => J (join X Y) = D₀) := by
  have d : Region M (fun Y => J (join X Y) = D₀) :=
    fun y => (g.1.graph ((RV.const X).join y)).eq (V.const D₀)
  obtain ⟨V,t⟩ := saturate ad d e
  apply (random_ae V).mono
  intro Y h
  obtain ⟨W,u,v⟩ := t Y h
  exact (g.2.2 _ _ (join_congr X u)).trans v

theorem atom_extensions (ad : AD M) (g : DegreeMap J) (e : Atom J X D₀) :
    AE (fun Y => StableLabel J (join X Y)) := by
  have d : Region M (fun Y => J Y = D₀) := fun y => (g.1.graph y).eq (V.const D₀)
  have a : Saturated (fun Y => J Y = D₀) := fun _ _ b p => (g.2.2 _ _ b).symm.trans p
  have q := full_atom ad g e
  apply (q.both (extension_twice ad d a q)).mono
  exact fun _ h => h.2.mono fun _ v => v.trans h.1.symm

theorem cofinal_atoms (ad : AD M) (g : DegreeMap J)
    (z : ∀ A₀, ∃ X D₀, TLe A₀ X ∧ Atom J X D₀) : OnCone (StableLabel J) := by
  apply cone_of_cofinal ad _ (stableD g) (fun _ _ => stable_transport g)
  intro A₀
  obtain ⟨X,D₀,l,t⟩ := z A₀
  obtain ⟨Y,p⟩ := (atom_extensions ad g t).exists_mem
  exact ⟨_,l.trans (join_l _ _),p⟩
end Labels

end Directed
