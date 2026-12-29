import RR.ModelTies

/-! A uniform positive graph procedure for all coordinate records. The
even part transmits the source verbatim. On the odd part the certificate
contains a source prefix and asks for one strict coordinate comparison.
The inverse reads the source and all strict margins positively. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {B r s : Real M} {k n m t : N M} {a b : Fn M}

def prefixWord (w : N M) :=
  tab (lo w) (fun i => S (ev (cp i (IU823FO.bool (look w i)))))

theorem prefixPC (h : Computes (Null M) a) :
    Computes (Null M) (fun i => prefixWord (a i)) := by
  have y := ident (o:=Null M) |>.right.pair ((h.ap ident.left).look ident.right).bool
  exact Computes.tab (r:=fun z i => S (ev (cp i (IU823FO.bool (look (a z) i)))))
    h.left (y.add y).succ

theorem prefix_spec (w : N M) (B r : Real M) :
    Shows (prefixWord w) (data B r) ↔ InCyl r w := by
  have h : Inside (fun i => S (ev (cp i (IU823FO.bool (look w i))))) := by
    have d := ident (o:=Null M) |>.pair ((kon w).look ident).bool
    exact (d.add d).succ.1
  unfold Shows prefixWord InCyl
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [look_tab h l,data,ev,(join_spec _ _ _).2,graph_spec,lo_cp,hi_cp]

def only (n : N M) := tab 1 (fun _ => n)

theorem onlyPC (h : Computes (Null M) a) :
    Computes (Null M) (fun i => only (a i)) :=
  Computes.tab (r:=fun z _ => a z) (kon _) (h.ap ident.left)

theorem only_spec (n : N M) (X : Real M) : Shows (only n) X ↔ bit X n = 1 := by
  have z : Inside (fun _ : N M => n) := (kon n (o:=Null M)).1
  unfold Shows only
  rw [lo_tab]
  constructor
  · intro h
    have u := h 0 (next _)
    rwa [look_tab z (n:=1) (i:=0) (next _)] at u
  intro h i l
  rwa [look_tab z l]

def requests (i t w : N M) :=
  let v := div2 i
  if hi v = 0 then only (S (ev (cp (lo v) t)))
  else extra (prefixWord w) (ev (ask (lo v) t (sample w) (lo w)))

def reader (M : Model.{u}) : Op M where
  live z := IU823FO.bool (hi (lo z)) = hi (lo z)
  need z := requests (lo (lo z)) (hi (lo z)) (hi z)
  test := Check.eq ident.left.right.bool ident.left.right
  asks := by
    have v := (compDiv (Null M)).ap ident.left.left
    have a := v.left.pair ident.left.right
    have b := askPC v.left ident.left.right ident.right ident.right.left
    exact v.right.ifz (onlyPC (a.add a).succ) (extraPC (prefixPC ident.right) (b.add b))

theorem read_even (B r : Real M) (k t w : N M) :
    Shows (requests (ev k) t w) (data B r) ↔ bit r k = t := by
  simp only [requests,div_even,lo_cp,hi_cp,ite_true,only_spec]
  rw [data,ev,(join_spec _ _ _).2,graph_spec,lo_cp,hi_cp]

theorem read_odd (B r : Real M) (k t w : N M) :
    Shows (requests (S (ev k)) t w) (data B r) ↔ InCyl r w ∧ Sees B k t r (lo w) := by
  simp only [requests,div_odd,lo_cp,hi_cp,ite_eq_right nz,extra_spec,prefix_spec]
  apply and_congr_right
  intro h
  have d := (sample_mem w).same h
  rw [data,ev,(join_spec _ _ _).1,Sees,ask,ask,path_local d]

def answer (B r : Real M) :=
  tape (fun i => if ∃ n, Sees B i 1 r n then 1 else 0)

theorem answer_yes (B r : Real M) (k : N M) : bit (answer B r) k = 1 ↔ ∃ n, Sees B k 1 r n := by
  have d : Inside (fun i => if ∃ n, Sees B i 1 r n then (1 : N M) else 0) :=
    graph_exists (Num.cond (D.exN (seesD B (Num.norm (V.root M)).up 1 (RV.const r)
      (Num.norm (V.last _)))) (Num.const _) (Num.const _))
  rw [answer,d.bit_tape]
  split
  · exact iff_of_true b1 (by assumption)
  exact iff_of_false (by rw [b0]; exact Ne.symm nz) (by assumption)

theorem read_answer (c : Coordinates B)
    (h : (∃ n, Sees B k 0 r n) ∨ ∃ n, Sees B k 1 r n) (t : N M) :
    (∃ w, IU823FO.bool t = t ∧ Shows (requests (S (ev k)) t w) (data B r)) ↔
      bit (answer B r) k = t := by
  have z : bit (answer B r) k = 0 ↔ ∃ n, Sees B k 0 r n := by
    constructor
    · intro u
      exact h.resolve_right fun a => nz (((answer_yes _ _ _).mpr a).symm.trans u)
    rintro ⟨n,d⟩
    have y : bit (answer B r) k = 0 ∨ bit (answer B r) k = 1 := by unfold bit; split <;> simp
    exact y.resolve_right fun a => ((answer_yes _ _ _).mp a).elim fun _ b => exclusive c b d
  constructor
  · rintro ⟨w,u,v⟩
    have a := ((read_odd _ _ _ _ _).mp v).2
    by_cases b : t = 0
    · subst t
      exact z.mpr ⟨_,a⟩
    rw [IU823FO.bool,ite_eq_right b] at u
    rw [← u] at a ⊢
    exact (answer_yes _ _ _).mpr ⟨_,a⟩
  intro e
  subst t
  have b : ∃ n, Sees B k (bit (answer B r) k) r n := by
    rcases h with h|h
    · rw [z.mpr h]; exact h
    rw [(answer_yes _ _ _).mpr h]; exact h
  obtain ⟨n,a⟩ := b
  exact ⟨Cyl r n,bit_bool _ _,(read_odd _ _ _ _ _).mpr ⟨own _ _,by rwa [Cyl,lo_tab]⟩⟩

theorem forward (c : Coordinates B)
    (h : ∀ k, (∃ n, Sees B k 0 r n) ∨ ∃ n, Sees B k 1 r n) :
    readings (reader M) B r = Listing.graph (join r (answer B r)) := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,readings,listed,graph_spec]
  simp only [Hits,Fires,reader,lo_cp,hi_cp]
  rcases parity (lo i) with ⟨k,e|e⟩
  · rw [e]
    simp only [read_even]
    rw [ev,(join_spec _ _ _).1]
    exact ⟨fun ⟨_,_,b⟩ => b,fun a => ⟨0,a ▸ bit_bool _ _,a⟩⟩
  rw [e,read_answer c (h k),ev,(join_spec _ _ _).2]

def reverse (M : Model.{u}) : Op M where
  live z := z = z
  need z :=
    let v := div2 (lo z)
    if hi v = 0 then only (cp (S (ev (cp (lo v) (hi z)))) 1)
    else only (cp (ev (lo (lo v))) (hi (lo v)))
  test := Check.eq ident ident
  asks := by
    have v := (compDiv (Null M)).ap ident.left
    have a := v.left.pair ident.right
    have b := v.left.left
    exact v.right.ifz (onlyPC ((a.add a).succ.pair (kon 1)))
      (onlyPC ((b.add b).pair v.left.right))

theorem backward (c : Coordinates B) (r : Real M) :
    Listing.run (reverse M) (Listing.graph (join r (answer B r))) = data B r := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed]
  rcases parity i with ⟨k,rfl|rfl⟩
  · simp only [Hits,Fires,reverse,lo_cp,hi_cp,div_even,ite_true,only_spec,
      graph_spec,true_and]
    simp only [data,ev,(join_spec _ _ _).2,(join_spec _ _ _).1,answer_yes]
    exact (reveal c r k).symm
  simp only [Hits,Fires,reverse,lo_cp,hi_cp,div_odd,ite_eq_right nz,only_spec,
      graph_spec,true_and]
  simp only [data,ev,(join_spec _ _ _).1,(join_spec _ _ _).2,graph_spec]
  exact ⟨fun ⟨_,u⟩ => u,fun u => ⟨0,u⟩⟩

theorem names (c : Coordinates B) :
    ∃ L, Small L ∧ ∀ x, ¬AllOpen L x → Names B (reader M) x := by
  obtain ⟨L,a,b⟩ := avoid_ties c
  exact ⟨L,a,fun x t => ⟨_,forward c (b x t),_,backward c x⟩⟩

end RR.Internal.Chart
