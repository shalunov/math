import IU222SignedReadout
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {b d i j k p q : N M}

/-- Start of the j-th d-bit block, after b initial bits. -/
def baseAt (b d j : N M) := iter b (fun _ u => plus u d) j

theorem baseD {b d j : Γ → N M} (a : Num A b) (v : Num A d) (u : Num A j) :
    Num A (fun t => baseAt (b t) (d t) (j t)) :=
  Num.iter (s:=fun t _ x => plus x (d t)) a u ((Num.norm (V.last _)).add v.up.up)

theorem baseComp (b d : N M) (o : Fn M) : Computes o (baseAt b d) :=
  Computes.loop (s:=fun _ _ x => plus x d) Computes.ident (Computes.kon b)
    (Computes.ident.right.right.add (Computes.kon _))

theorem base_zero (b d : N M) : baseAt b d 0 = b :=
  iter_zero _ (fun _ x => x.add (Num.const _))
theorem base_s (b d j : N M) : baseAt b d (S j) = plus (baseAt b d j) d :=
  iter_succ _ (fun _ x => x.add (Num.const _)) _

theorem base_inc (h : 0 < d) (b j : N M) : baseAt b d j < baseAt b d (S j) := by
  rw [base_s]
  simpa only [p0] using strictR (baseAt b d j) h

theorem base_cover (h : 0 < d) (b j : N M) : j ≤ baseAt b d j :=
  rising (baseComp b d (fun _ => 0)).1 (base_inc h b) j

theorem base_mono (b d : N M) (e : i ≤ j) : baseAt b d i ≤ baseAt b d j := by
  obtain ⟨u,rfl⟩ := IU821FO.apart e
  apply D.ind (r:=fun m => baseAt b d i ≤ baseAt b d (plus i m)) _ _ _ u
  · exact (Num.const _).le (baseD (Num.const _) (Num.const _)
      ((Num.const _).add (Num.norm (V.root M))))
  · rw [p0]; exact refl _
  · intro m l; rw [ps,base_s]; exact ll l (leP _ _)

def site (b d j p : N M) := plus (baseAt b d j) p

theorem siteD {b d j p : Γ → N M} (a : Num A b) (v : Num A d)
    (u : Num A j) (t : Num A p) : Num A (fun z => site (b z) (d z) (j z) (p z)) :=
  (baseD a v u).add t

theorem site_lt (h : p < d) (b i : N M) : site b d i p < baseAt b d (S i) := by
  rw [base_s]; exact strictR _ h

theorem before (h : p < d) (b : N M) (a : i < j) : site b d i p < baseAt b d j :=
  tll (site_lt h b i) (base_mono _ _ (Sle.mpr a))

def block (b d k : N M) := minim (fun j => k < baseAt b d (S j))

theorem blockD {b d k : Γ → N M} (a : Num A b) (v : Num A d) (u : Num A k) :
    Num A (fun t => block (b t) (d t) (k t)) :=
  minD (P:=fun t j => k t < baseAt (b t) (d t) (S j))
    (u.up.lt (baseD a.up v.up (Num.norm (V.last _)).s))

theorem block_spec (h : 0 < d) (b k : N M) :
    Smallest (fun j => k < baseAt b d (S j)) (block b d k) :=
  min_spec (fun j => (Num.const _).lt (baseD (Num.const _) (Num.const _) j.s))
    ⟨k,tll (next k) (base_cover h b _)⟩

theorem blockComp (h : 0 < d) (b : N M) (o : Fn M) : Computes o (block b d) := by
  apply (Computes.ident.left.iflt ((baseComp b d o).ap Computes.ident.right.succ)
    (Computes.kon 0) (Computes.kon 1)).search
  intro k
  have a := block_spec h b k
  exact ⟨by rw [lo_cp,hi_cp,ite_eq_left a.1],fun j l => by
    rw [lo_cp,hi_cp,ite_eq_right (a.2 _ l)]; exact nz⟩

theorem block_site (h : p < d) (b i : N M) : block b d (site b d i p) = i := by
  have a := block_spec (llt (zle _) h) b (site b d i p)
  exact a.eq ⟨site_lt h _ _,fun j l => nlt (ll (base_mono _ _ (Sle.mpr l)) (leP _ _))⟩

theorem block_left (h : 0 < d) (a : b ≤ k) : baseAt b d (block b d k) ≤ k := by
  have z := block_spec h b k
  generalize block b d k = i at z ⊢
  rcases casesN i with rfl|⟨j,rfl⟩
  · rwa [base_zero]
  exact (total _ _).resolve_right (z.2 j (next _))

theorem block_digit (h : 0 < d) (a : b ≤ k) :
    ∃ p, p < d ∧ k = site b d (block b d k) p := by
  have v := (block_spec h b k).1
  dsimp only at v
  rw [base_s] at v
  exact (split_sum _ _ _ v).resolve_left (nlt (block_left h a))

theorem block_before (h : 0 < d) (a : b ≤ k) (v : k < baseAt b d j) :
    block b d k < j :=
  (split_lt _ _).resolve_right (fun e => nlt (ll (base_mono b d e) (block_left h a)) v)

end IU222FO.Decode
