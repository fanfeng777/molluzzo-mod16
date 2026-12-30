import Criterion

/-!
Data from Section 4, with explicit lengths to preserve leading zeros.
The last auxiliary record is derived from the Chappelon construction,
in the notation of Lin, Table S15, with q = 0. It starts at length 0
and supplies a witness with both delays zero and period 192.
-/
namespace Codes

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def c31 : Record16 := ⟨96, 31, 16, 16, 0, 0x1a0c6986a8d09a26,
  0x4f26a29cf4042102ec9852ee8f6aa2183cc4e946ec141226cfaeaa1c7c0ca18ae418dae60fe2aa98b4cc69cee4949a2e,
  0x0⟩

theorem cert31 : c31.check = true := by decide +kernel

theorem valid31 : c31.Valid := c31.valid cert31

def c32 : Record16 := ⟨96, 32, 16, 16, 0, 0x492a0a3aa925972e,
  0x84f4e7e75d2c42762d699ba6c0782fa3d9ec8672eda59fe60cfc676f55acca7eade193264870af2bd16c0e7a6d2d9766,
  0x0⟩

theorem cert32 : c32.check = true := by decide +kernel

theorem valid32 : c32.Valid := c32.valid cert32

def c63 : Record16 := ⟨96, 63, 32, 28, 4, 0xde4c650e601c52a20ba2e298f804,
  0xe54aa05c9ae2cb66621c384c258628d05aaa0baa6210f88ced4220dc1262cbeee21c3844a586a0505a2203226a18f084,
  0x0d2a⟩

theorem cert63 : c63.check = true := by decide +kernel

theorem valid63 : c63.Valid := c63.valid cert63

def c64 : Record16 := ⟨96, 64, 32, 19, 13, 0x49aa4e72e9a153a28c7,
  0xca3af116402b22d251f6e4430afe75de84a76a965d3e2847423af11e482b22da51fe64c30a7efdde0427e296d5b620cf,
  0x84a76a16d53ea⟩

theorem cert64 : c64.check = true := by decide +kernel

theorem valid64 : c64.Valid := c64.valid cert64

def c95 : Record16 := ⟨96, 95, 0, 4, 0, 0xd07f,
  0x204851b85978ccaa5354bb726004d57095f48ceed71c7776a0c05938d1704c225bd4337ae08cddf01dfc0c66df9cff7e,
  0x0⟩

theorem cert95 : c95.check = true := by decide +kernel

theorem valid95 : c95.Valid := c95.valid cert95

def c96 : Record16 := ⟨96, 96, 0, 4, 0, 0x519f,
  0x9ce27c7466f81e02d67a0ad290aab8f026bc1a4212fec2169462f47ce67016825e728a5a982a30f8a63412c29af6429e,
  0x0⟩

theorem cert96 : c96.check = true := by decide +kernel

theorem valid96 : c96.Valid := c96.valid cert96

def c192 : Record16 := ⟨192, 0, 0, 0, 0, 0x0,
  0x0477616642cd18cae8de770ee855af4a200bfca826b2554ccc33ed2e0e49d0866496338aa0112b02ec87b464a27a11c884ff69e6cac59842e05eff0668dda7caa8037c202e32dd444cbbe5ae8641500e6c16bb8220992382648f34ecaafa99c0,
  0x0⟩

theorem cert192 : c192.check = true := by decide +kernel

theorem valid192 : c192.Valid := c192.valid cert192

end Codes

