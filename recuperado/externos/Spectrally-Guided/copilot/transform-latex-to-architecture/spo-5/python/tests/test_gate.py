from spo5.pipeline import run_spo5, Spo5Config


def test_composite_exponent_rejected():
    r = run_spo5(15, Spo5Config(d_max=100, sieve_k_max=1000))
    assert r.exponent_is_prime is False
    assert r.rejected_reason is not None
