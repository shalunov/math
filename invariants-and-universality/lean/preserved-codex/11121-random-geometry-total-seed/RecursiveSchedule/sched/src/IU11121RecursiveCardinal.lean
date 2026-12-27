import IU11121RecursiveFrontier
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem below_next (nw : V.Next w k) (cw : V.InfiniteCard w) (h : V.mem n k) :
    V.AtMost n w := by
  obtain ⟨a,ha,e,le⟩ := initial (ord_mem nw.1.1 h)
  have m : V.mem a k := le.elim (fun t => t.symm ▸ h) (fun t => nw.1.1.1 _ h _ t)
  rcases nw.1.1.2.2 _ _ m nw.2.1 with t|t|t
  · exact t ▸ small_of_equinum e
  · exact ZFCModel.trans (small_of_equinum e) (sub_bound (cw.1.1.1 _ t))
  · rcases nw.2.2 _ ha t with p|p
    · rw [← p] at m
      exact (not_self V _ m).elim
    exact (not_self V _ (nw.1.1.1 _ m _ p)).elim

theorem prod_size (inf : V.InfiniteCard k) (pr : ProdSet V.toSets a b p)
    (ha : V.AtMost a k) (hb : V.AtMost b k) : V.AtMost p k := by
  obtain ⟨K,hK⟩ := V.cartesian k k
  exact ZFCModel.trans (product_bound pr hK ha hb) (square inf hK)

theorem interval_size (int : Interval V.toSets i) (bound : V.AtMost (V.power V.omega) k) :
    V.AtMost i k := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨_,_,h⟩ := int
  have sub : V.sub i (V.power Q) := by
    intro x hx
    apply (V.laws.power_spec _ _).mpr
    intro z hz
    obtain ⟨a,b,⟨ha,hb,_,eq⟩,_⟩ := (((h _).mp hx).1.2.1 _ hz).1
    exact (sq _).mpr ⟨a,b,ha,hb,eq⟩
  exact ZFCModel.trans (sub_bound sub) (ZFCModel.trans (power_mono (V.omega_square sq)) bound)

theorem plane_size (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (inf : V.InfiniteCard k) (bound : V.AtMost (V.power V.omega) k) :
    V.AtMost d k := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨U,cu⟩ := V.cartesian V.omega Q
  have qm := V.omega_square sq
  have um := prod_size (V := V) ⟨V.omega_card,.inl rfl⟩ cu (V.refl_bound _) qm
  have qk := ZFCModel.trans (power_mono qm) bound
  have uk := ZFCModel.trans (power_mono um) bound
  obtain ⟨E,hE⟩ := V.cartesian (V.power U) (V.power U)
  obtain ⟨F,hF⟩ := V.cartesian (V.power Q) V.omega
  obtain ⟨J,hJ⟩ := V.cartesian E F
  have size := prod_size (V := V) inf hJ (prod_size inf hE uk uk)
    (prod_size inf hF qk (small_omega inf))
  obtain ⟨T,hT⟩ := V.relate d J (push i (V.env V.omega))
    (fun z => ∃ e f A B C n, z 1 = V.ordered e f ∧ e = V.ordered A B ∧ f = V.ordered C n ∧
      (∀ H, V.sub H (z 3) → (∃ j, V.mem j H) →
        ∃ j, V.mem j H ∧ ∀ m, V.atPair C j m → ¬ V.mem m H) ∧
      ∀ x y, V.mem x (z 2) → V.mem y (z 2) → ∃ v, (V.sub v (z 3) ∧
        ∀ j, V.mem j (z 3) → (V.mem j v ↔ ¬ (Below V A j x ∨ Below V B j y ∨ Seen V C j v))) ∧
        (V.mem n v ↔ V.atPair (z 0) x y)) (by unfold Below Seen; sets16410)
  refine ZFCModel.trans (disjoint_codes hT ?_ ?_) size
  · intro a ma
    obtain ⟨A,B,C,n,pg,hn,dec⟩ := code bi prod sq cu ma
    have e := (prod_mem (V := V) hE).mpr ⟨(V.laws.power_spec _ _).mpr pg.1,
      (V.laws.power_spec _ _).mpr pg.2.1⟩
    have f := (prod_mem (V := V) hF).mpr ⟨(V.laws.power_spec _ _).mpr pg.2.2.1,hn⟩
    exact ⟨_,(prod_mem (V := V) hJ).mpr ⟨e,f⟩,_,_,A,B,C,n,rfl,rfl,rfl,pg.2.2.2.2.2,dec⟩
  rintro a z y ma mz _ ⟨e,f,A,B,C,n,eq,g,h,rk,dec⟩ ⟨e',f',A',B',C',n',eq',g',h',_,dec'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (g.symm.trans g')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (h.symm.trans h')
  have sub := fun w m => (V.laws.power_spec _ _).mp (prod.2.1.1 w m)
  exact exact_read (n := n) (A := A) (B := B) (C := C) rk prod.1 (sub _ ma) (sub _ mz) dec dec'

end
end IU11121.Spectra.Recursive
