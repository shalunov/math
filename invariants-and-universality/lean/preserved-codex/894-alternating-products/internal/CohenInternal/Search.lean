import CohenInternal.Semantics
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Representation (indexed)
open IU823FO.Machine (Smallest)

theorem acceptance_program (W : Real M) (n : N M) (p : Op M) :
    ∃ d : Op M, ∀ j B, Accepted W n p j B ↔ Hits d (graph B) j := by
  obtain ⟨s,h,k⟩ := compile_gates W n p
  refine ⟨indexed (look s 0),fun j B => ?_⟩
  obtain ⟨H,u,f⟩ := section_exists h k j
  have t := (f 0 B).trans (run_spec _ _ _)
  constructor
  · rintro ⟨T,v,l⟩
    exact t.mp ((sections_unique v u B).mp l)
  exact fun y => ⟨H,u,t.mpr y⟩

theorem firesPC (B : Real M) (p : Op M) (f : Computes (bit B) a) (g : Computes (bit B) b) :
    Check (bit B) (fun i => Fires p (graph B) (a i) (b i)) := by
  let h := f.pair g
  let u := (lift (o:=bit B) p.asks).ap h
  let v := (u.ap ident.left).look ident.right
  simp only [Fires,Shows,graph_spec]
  exact ((show Check (bit B) p.live from lift p.test).pre h).both
    (checkEvery (T:=fun i j => bit B (lo (look (p.need (cp (a i) (b i))) j)) =
      hi (look (p.need (cp (a i) (b i))) j))
      (Check.eq ((Computes.self (bitIn B)).ap v.left) v.right) u.left)

def OffersTable (B : Real M) (d : Op M) (j u z : N M) :=
  Fires d (graph B) (cp (cp j (lo z)) u) (hi z)

def Commits (B : Real M) (d : Op M) (j u z : N M) :=
  Smallest (OffersTable B d j u) z

theorem commitsPC (B : Real M) (d : Op M) {j u z : Fn M}
    (a : Computes (bit B) j) (b : Computes (bit B) u) (c : Computes (bit B) z) :
    Check (bit B) (fun i => Commits B d (j i) (u i) (z i)) := by
  apply (firesPC B d ((a.pair c.left).pair b) c.right).both
  apply checkEvery (T:=fun i t => ¬OffersTable B d (j i) (u i) t) _ c
  exact (firesPC B d (((a.ap ident.left).pair ident.right.left).pair
    (b.ap ident.left)) ident.right.right).neg

theorem Commits.unique {d : Op M} (a : Commits B d i j k) (b : Commits B d i j w) :
    k = w := anti ((total k w).resolve_right fun h => a.2 _ h b.1)
      ((total w k).resolve_right fun h => b.2 _ h a.1)

/-- One search program for every level, table and cylinder tuple. Its
finite witness z encodes the committed table as lo z. This is a partial
search and makes no assertion of termination on empty inputs. -/
theorem first_table (W : Real M) (n : N M) (p : Op M) :
    ∃ d : Op M, ∀ B j u,
      (∀ z, Commits B d j u z → Accepted W n p (cp (cp j (lo z)) u) B) ∧
      ((∃ t, Accepted W n p (cp (cp j t) u) B) ↔ ∃ z, Commits B d j u z) := by
  obtain ⟨d,h⟩ := acceptance_program W n p
  refine ⟨d,fun B j u => ⟨fun z w => (h _ _).mpr ⟨_,w.1⟩,?_⟩⟩
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨v,g⟩ := (h _ _).mp a
    have c : Check (bit B) (OffersTable B d j u) :=
      firesPC B d (((kon j).pair ident.left).pair (kon u)) ident.right
    exact ⟨_,min_spec c.localPred ⟨cp t v,by simp only [OffersTable,lo_cp,hi_cp];exact g⟩⟩
  rintro ⟨z,w⟩
  exact ⟨lo z,(h _ _).mpr ⟨_,w.1⟩⟩

end CohenWords.Internal
