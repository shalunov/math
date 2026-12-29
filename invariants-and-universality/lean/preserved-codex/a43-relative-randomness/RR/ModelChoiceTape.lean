import RR.ModelFirstRule

/-! A single selector on the rounding column for any total positive
multivalued rule on a represented point. The graph name of the point
is built using only this column. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {X R Z r : Real M} {p q : Op M} {a : Fn M}

def evenWord (w : N M) := tab (lo w) (fun j => ev (look w j))

theorem evenPC (h : Computes (Null M) a) :
    Computes (Null M) (fun i => evenWord (a i)) := by
  have b := (h.ap ident.left).look ident.right
  exact Computes.tab (r:=fun i j => ev (look (a i) j)) h.left (b.add b)

theorem even_spec (R r : Real M) (w : N M) :
    Shows (evenWord w) (data R r) ↔ Shows w R := by
  have u : Inside (fun i => ev (look w i)) := graph_exists (by unfold ev; fw)
  unfold Shows evenWord
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [look_tab u l,ev,data,(join_spec _ _ _).1]

def lift (p : Op M) : Op M where
  live z :=
    let t := div2 (lo z)
    if hi t = 0 then p.live (cp (lo t) (hi z)) else z = z
  need z :=
    let t := div2 (lo z)
    if hi t = 0 then evenWord (p.need (cp (lo t) (hi z))) else only (lo z)
  test := by
    have t := (compDiv (Null M)).ap ident.left
    exact Finite.selectPC (Check.eq t.right (kon 0))
      (p.test.pre (t.left.pair ident.right)) (Check.eq ident ident)
  asks := by
    have t := (compDiv (Null M)).ap ident.left
    exact t.right.ifz (evenPC (p.asks.ap (t.left.pair ident.right))) (onlyPC ident.left)

theorem lifted (p : Op M) (R r : Real M) :
    Listing.run (lift p) (data R r) = data (Listing.run p R) r := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed]
  rcases parity i with ⟨k,rfl|rfl⟩
  · simp only [Hits,Fires,lift,lo_cp,hi_cp,div_even,ite_true,even_spec]
    rw [ev,data,(join_spec _ _ _).1,listed]
    rfl
  simp only [Hits,Fires,lift,lo_cp,hi_cp,div_odd,ite_eq_right nz,true_and,only_spec]
  simp only [data,ev,(join_spec _ _ _).2]
  exact ⟨fun ⟨_,v⟩ => v,fun v => ⟨0,v⟩⟩

def strip (M : Model.{u}) : Op M where
  live z := z = z
  need z := only (ev (lo z))
  test := Check.eq ident ident
  asks := onlyPC (ident.left.add ident.left)

theorem stripped (R r : Real M) :
    Listing.run (strip M) (data R r) = R := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed]
  simp only [Hits,Fires,strip,lo_cp,true_and,only_spec,data,ev,(join_spec _ _ _).1]
  exact ⟨fun ⟨_,v⟩ => v,fun v => ⟨0,v⟩⟩

def viaGraph (p : Op M) := chain p (chain (strip M) (Chart.reverse M))
def select (p q : Op M) := chain (first (viaGraph p)) (chain (reader M) (lift q))

theorem graph_run (p : Op M) (h : Coordinates Z) (r : Real M) :
    Listing.run (viaGraph p) (Listing.graph (join r (answer Z r))) = Listing.run p Z := by
  rw [viaGraph,chain_run,chain_run,backward h,stripped]

theorem select_spec (p : Op M) (z : Coordinates Z) (qz : Listing.run q R = Z)
    (a : ∀ i, (∃ n, Sees Z i 0 r n) ∨ ∃ n, Sees Z i 1 r n) (i : N M) :
    Hits (select p q) (data R r) i ↔
    Hits (first (viaGraph p)) (Listing.graph (join r (answer Z r))) i := by
  have u := forward z a
  unfold readings at u
  rw [← listed,← listed,select,chain_run,chain_run,lifted,qz,u]

theorem select_one (z : Coordinates Z) (qz : Listing.run q R = Z)
    (a : ∀ i, (∃ n, Sees Z i 0 r n) ∨ ∃ n, Sees Z i 1 r n)
    (tot : ∀ n, ∃ k, Hits p Z (cp n k)) :
    Single (select p q) R r ∧ ∀ n, Hits p Z (cp n (indexAt (select p q) R r n)) := by
  have g (i) : Hits (viaGraph p) (Listing.graph (join r (answer Z r))) i ↔ Hits p Z i := by
    rw [← listed,← listed,graph_run p z]
  have w (n) : ∃ k, Hits (select p q) (data R r) (cp n k) ∧
      (∀ j, Hits (select p q) (data R r) (cp n j) → j = k) ∧ Hits p Z (cp n k) := by
    obtain ⟨k,h⟩ := tot n
    obtain ⟨u,l,t,j⟩ := choose_rule (viaGraph p) _ n ⟨k,(g _).mpr h⟩
    exact ⟨u,(select_spec p z qz a _).mpr l,
      fun _ d => t _ ((select_spec p z qz a _).mp d),(g _).mp j⟩
  have d : Single (select p q) R r := by
    intro n
    obtain ⟨k,h,j,_⟩ := w n
    exact ⟨k,h,j⟩
  refine ⟨d,fun n => ?_⟩
  obtain ⟨k,h,_,v⟩ := w n
  rwa [(index_spec d _ _).mp h]

theorem choose_column (z : Coordinates Z) (qz : Below Z R)
    (tot : ∀ n, ∃ k, Hits p Z (cp n k)) :
    ∃ (q : Op M) (L : Real M), Small L ∧ ∀ r, ¬AllOpen L r →
      Single (focus q) R r ∧ ∀ n, Hits p Z (cp n (indexAt (focus q) R r n)) := by
  obtain ⟨q,w⟩ := qz
  obtain ⟨L,d,a⟩ := column_ties z 0
  refine ⟨select p q,L,d,fun r h => ?_⟩
  have t := select_one z w (a r h) tot
  exact ⟨(focus_single _ _ _).mpr t.1,fun n => by rw [focus_index]; exact t.2 n⟩

end RR.Internal.Rounding
